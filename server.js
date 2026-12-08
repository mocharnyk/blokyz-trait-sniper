/**
 * Blokyz Trait Sniper — server + dashboard
 * ---------------------------------------------------------
 * One process that:
 *  - Listens to OpenSea's Stream API for new listings
 *  - Evaluates each listing against your editable "rules"
 *    (trait, price ceiling, floor tolerance, on/off)
 *  - Auto-buys matches via the OpenSea SDK
 *  - Serves a local dashboard (http://localhost:PORT) where
 *    you edit rules live and watch activity, with no restart needed
 *
 * SECURITY: PRIVATE_KEY controls real funds. Keep .env private,
 * use a dedicated hot wallet, and start with a low maxPriceEth
 * per rule until you trust the setup.
 */

import 'dotenv/config';
import fs from 'fs/promises';
import path from 'path';
import express from 'express';
import { ethers } from 'ethers';
import { OpenSeaStreamClient } from '@opensea/stream-js';
import { OpenSeaSDK, Chain } from '@opensea/sdk';
import WebSocket from 'ws';

const CONFIG_PATH = path.resolve('./config.json');
const {
  PRIVATE_KEY,
  RPC_URL,
  OPENSEA_API_KEY,
  COLLECTION_SLUG,
  DASHBOARD_PORT,
} = process.env;

if (!PRIVATE_KEY || !RPC_URL || !OPENSEA_API_KEY || !COLLECTION_SLUG) {
  console.error('Missing required .env values. Copy .env.example to .env and fill it in.');
  process.exit(1);
}

// ---------- shared state ----------
let config = JSON.parse(await fs.readFile(CONFIG_PATH, 'utf-8'));
if (!config.autoOffers) config.autoOffers = [];
if (!config.autoRelistings) config.autoRelistings = [];
if (typeof config.autoRelistEnabled !== 'boolean') config.autoRelistEnabled = true;
// Default ON: right after the reveal, computed floors for a brand-new
// Archetype trait will be based on whatever chaotic/underpriced listings
// exist in the first minutes — auto-relisting a genuinely rare pull at that
// floor could dump real value. Hold rare snipes for a manual pricing
// decision instead, until the person is confident the market has settled.
if (typeof config.archetypeHoldMode !== 'boolean') config.archetypeHoldMode = true;
let currentFloorEth = null;
let lastFloorCheck = null;
const activityLog = []; // most recent first, capped
const MAX_LOG = 200;

const WETH_ADDRESS = '0xC02aaA39b223FE8D0A0e5C4F27eAD9083C756Cc2';
const WETH_ABI = ['function balanceOf(address) view returns (uint256)'];
const OFFER_DURATION_SECONDS = 30 * 60; // 30 minutes — auto-renewed before expiry, see renewExpiringOffers()
const RELIST_DURATION_SECONDS = 30 * 60; // 30 minutes — auto-renewed at fresh trait floor, see renewExpiringRelistings()
const RELIST_UNDERCUT_PCT = 0.5; // list 0.5% below the computed trait floor, to be the cheapest option and sell first
// Never relist below what it would take to at least break even after fees,
// plus a minimum profit margin — regardless of how low the market floor is.
// 6% covers OpenSea's ~1% platform fee + this collection's 5% creator
// royalty (both come out of the SELLER's proceeds, confirmed on OpenSea's
// collection page: "5% CREATOR FEE"). If the floor-based undercut price
// would fall below this minimum, we list at the minimum instead and just
// wait for the market — we do NOT sell at a loss to chase the floor.
const RELIST_FEES_PCT = 6;
const RELIST_MIN_MARGIN_PCT = 5;
let cachedBalances = { eth: null, weth: null, lastCheck: null };

function logEvent(entry) {
  activityLog.unshift({ time: new Date().toISOString(), ...entry });
  if (activityLog.length > MAX_LOG) activityLog.length = MAX_LOG;
}

// Serialize config writes. Many timers and request handlers mutate `config`
// and call saveConfig() — during the reveal several can fire in the same tick.
// Two overlapping fs.writeFile() calls to the same path can interleave and
// leave a truncated / corrupt config.json. Chaining them guarantees each write
// completes before the next starts; each writes the latest `config` anyway.
// Also write to a temp file + rename so a crash mid-write can't corrupt it.
let _saveChain = Promise.resolve();
async function saveConfig() {
  _saveChain = _saveChain
    .catch(() => {})
    .then(async () => {
      const tmp = CONFIG_PATH + '.tmp';
      await fs.writeFile(tmp, JSON.stringify(config, null, 2));
      await fs.rename(tmp, CONFIG_PATH);
    })
    .catch((err) => {
      console.error('[saveConfig ERROR]', err);
      logEvent({ type: 'error', message: `Не вдалось зберегти config.json: ${err.message}` });
    });
  return _saveChain;
}

// ---------- wallet + SDK ----------
// Two providers on purpose:
//  - `provider` / `wallet` / `openseaSDK`: normal gas, used for auto-offers
//    (creating and off-chain cancelling bids) — no need to overpay gas there,
//    cancellation is free and placing a bid isn't a race against time.
//  - `boostedProvider` / `walletBoosted` / `openseaSDKBoosted`: gas price
//    boosted above market, used ONLY for fulfilling listings (the actual
//    snipe) — that's the one situation where winning a race against other
//    bots' transactions actually matters.
// Both wallets share the same private key/address; only the gas behavior differs.
// Raised from 15% to 100% (2x base fee) 2026-09-11, reveal day, on request —
// a real block builder orders competing fulfillments by who pays more, so a
// thin boost loses races we could otherwise win. Trades a bit of margin on
// EVERY snipe for a materially better win rate; revisit after the reveal
// settles down if that trade stops being worth it.
const GAS_BOOST_PCT = 100n;
// If our normal-gas attempt fails for a reason other than InvalidTime (most
// likely: someone else's transaction filled the order first), we get ONE
// aggressive-gas retry — not every attempt, only when the cheap shot didn't
// work. We have no mempool visibility to see a competitor's gas bid in
// advance, so this is the practical equivalent: react to failure by trying
// harder once, rather than always overpaying. Expressed as a percentage of
// the network's CURRENT base fee (not a fixed USD amount) so it scales with
// network conditions automatically — a flat dollar ceiling would be a huge
// multiplier when the network is quiet and barely move the needle when it's
// congested, which is backwards from what we actually want.
const AGGRESSIVE_GAS_BOOST_PCT = 400n; // ~5x current base fee for the one aggressive retry
// MINIMUM priority fee floors, in gwei — see the class comment below for why
// these exist. Normal path: small but real (2 gwei costs almost nothing on an
// ETH mainnet base fee of ~0.5-1 gwei, but is infinitely more than zero).
// Aggressive path: high enough to beat a casual competitor (confirmed
// 2026-09-11: a real winning bid on this collection used a 20 gwei tip).
const MIN_PRIORITY_FEE_GWEI = 2n;
const MIN_PRIORITY_FEE_GWEI_AGGRESSIVE = 20n;
// Each boost level gets its OWN immutable provider instance. Previously this
// was a single provider with a mutable `boostPct` field that was raised to
// AGGRESSIVE for one retry and reset in a `finally`. That races badly when two
// snipes run at the same time (multiple matching listings in the same moment —
// entirely expected during the reveal): snipe A raises the shared boost while
// snipe B is mid-fulfill, or A's reset lands while B still needs the boost.
// With separate instances there is no shared mutable state to stomp on.
class BoostedGasProvider extends ethers.JsonRpcProvider {
  constructor(url, boostPct, minPriorityFeeGwei) {
    super(url);
    this.boostPct = boostPct;
    this.minPriorityFeeWei = ethers.parseUnits(String(minPriorityFeeGwei), 'gwei');
  }
  async getFeeData() {
    const feeData = await super.getFeeData();
    const boost = (value) => (value != null ? (value * (100n + this.boostPct)) / 100n : value);
    // CRITICAL: a %-boost of a near-zero (or literally zero) base value is
    // still near-zero. Ethereum mainnet's suggested priority fee genuinely IS
    // 0 during quiet periods — confirmed live 2026-09-11 — which silently
    // defeated the entire "boosted gas" mechanism: multiplying 0 by any
    // percentage is 0, so our transactions carried NO tip at all while a real
    // competitor paid 20 gwei and got included first. Floor the priority fee
    // at a real minimum regardless of what the RPC suggests, then rebuild
    // maxFeePerGas around it so it still covers baseFee + our floored tip.
    const boostedPriority = boost(feeData.maxPriorityFeePerGas) ?? 0n;
    const priorityFeePerGas = boostedPriority < this.minPriorityFeeWei ? this.minPriorityFeeWei : boostedPriority;
    const boostedMaxFee = boost(feeData.maxFeePerGas) ?? boost(feeData.gasPrice) ?? 0n;
    const baseComponent = boostedMaxFee > boostedPriority ? boostedMaxFee - boostedPriority : boostedMaxFee;
    const maxFeePerGas = baseComponent + priorityFeePerGas;
    return new ethers.FeeData(boost(feeData.gasPrice), maxFeePerGas, priorityFeePerGas);
  }
}

const provider = new ethers.JsonRpcProvider(RPC_URL);
const wallet = new ethers.Wallet(PRIVATE_KEY, provider);
const openseaSDK = new OpenSeaSDK(wallet, {
  chain: Chain.Mainnet,
  apiKey: OPENSEA_API_KEY,
});

// Normal snipe path: +100% over market gas, floored at MIN_PRIORITY_FEE_GWEI.
const boostedProvider = new BoostedGasProvider(RPC_URL, GAS_BOOST_PCT, MIN_PRIORITY_FEE_GWEI);
const walletBoosted = new ethers.Wallet(PRIVATE_KEY, boostedProvider);
const openseaSDKBoosted = new OpenSeaSDK(walletBoosted, {
  chain: Chain.Mainnet,
  apiKey: OPENSEA_API_KEY,
});

// One-shot aggressive retry path: +400% over market gas, floored at
// MIN_PRIORITY_FEE_GWEI_AGGRESSIVE. Separate fixed instance so it never
// affects the normal path, even under concurrent buys.
const aggressiveProvider = new BoostedGasProvider(RPC_URL, AGGRESSIVE_GAS_BOOST_PCT, MIN_PRIORITY_FEE_GWEI_AGGRESSIVE);
const walletAggressive = new ethers.Wallet(PRIVATE_KEY, aggressiveProvider);
const openseaSDKAggressive = new OpenSeaSDK(walletAggressive, {
  chain: Chain.Mainnet,
  apiKey: OPENSEA_API_KEY,
});

const wethContract = new ethers.Contract(WETH_ADDRESS, WETH_ABI, provider);
async function hasEnoughWeth(amountEth) {
  try {
    const balance = await wethContract.balanceOf(wallet.address);
    return balance >= ethers.parseUnits(String(amountEth), 18);
  } catch (err) {
    logEvent({ type: 'error', message: `WETH balance check failed: ${err.message}` });
    return true; // don't block on a check failure — let the actual offer call surface the real error
  }
}

async function refreshBalances() {
  try {
    const [ethBal, wethBal] = await Promise.all([
      provider.getBalance(wallet.address),
      wethContract.balanceOf(wallet.address),
    ]);
    cachedBalances = {
      eth: ethers.formatEther(ethBal),
      weth: ethers.formatEther(wethBal),
      lastCheck: new Date().toISOString(),
    };
  } catch (err) {
    logEvent({ type: 'error', message: `Balance refresh failed: ${err.message}` });
  }
}
await refreshBalances();
setInterval(refreshBalances, 15_000);

// ---------- collection traits (for dashboard dropdowns) ----------
let cachedTraits = { categories: {}, counts: {} };
let collectionContract = null; // fetched once, lazily — never changes for a collection
async function refreshTraits() {
  try {
    const res = await fetch(
      `https://api.opensea.io/api/v2/traits/${COLLECTION_SLUG}`,
      { headers: { 'x-api-key': OPENSEA_API_KEY } }
    );
    const data = await res.json();
    if (data?.counts) cachedTraits = data;
  } catch (err) {
    logEvent({ type: 'error', message: `Traits refresh failed: ${err.message}` });
  }
}
await refreshTraits();
setInterval(refreshTraits, 10 * 60_000); // traits rarely change, refresh every 10 min

// ---------- floor tracking ----------
async function refreshFloor() {
  try {
    const res = await fetch(
      `https://api.opensea.io/api/v2/collections/${COLLECTION_SLUG}/stats`,
      { headers: { 'x-api-key': OPENSEA_API_KEY } }
    );
    const data = await res.json();
    currentFloorEth = data?.total?.floor_price ?? currentFloorEth;
    lastFloorCheck = new Date().toISOString();
  } catch (err) {
    logEvent({ type: 'error', message: `Floor refresh failed: ${err.message}` });
  }
}
await refreshFloor();
setInterval(refreshFloor, 60_000);

// ---------- matching logic ----------
function traitPresent(traits, traitType, value) {
  return (traits || []).some(
    (t) =>
      t.trait_type?.toLowerCase() === String(traitType).toLowerCase() &&
      String(t.value).toLowerCase() === String(value).toLowerCase()
  );
}

// A rule matches a token's traits when EITHER:
//  - rule.criteria is a non-empty array: EVERY {trait_type, value} in it must
//    be present. Used for the archetype reveal rules, which pin Era +
//    Archetype together so an archetype name that turns out not to be
//    globally unique across the collection can't fire on the wrong Era.
//  - otherwise: the single rule.trait_type / rule.value pair must be present.
// All comparisons case-insensitive (unchanged from before).
function ruleMatchesTraits(rule, traits) {
  if (Array.isArray(rule.criteria) && rule.criteria.length) {
    return rule.criteria.every((c) => traitPresent(traits, c.trait_type, c.value));
  }
  return traitPresent(traits, rule.trait_type, rule.value);
}

function findMatchingRule(item) {
  const traits = item?.nft?.traits || item?.item?.metadata?.traits || [];
  return config.rules.find((rule) => rule.enabled && ruleMatchesTraits(rule, traits));
}

// Reveal watch: the collection reveal will add a brand-new trait (expected to
// be "Archetype", NOT confirmed) and probably flip "Status" away from
// "Reveal 1". We can't know the exact field name in advance, so log loudly the
// first time an unknown trait_type shows up, or "Status"/"Archetype"-ish gets
// a new value — so it's obvious in the process logs the moment the reveal lands and
// we can confirm the real field name against the archetype rules.
const seenTraitValues = {
  Era: new Set(['Prehistoric', 'Medieval', 'Modern', 'Future', 'Far Future', 'Forgotten']),
  Faction: new Set(['Non Aligned', 'Order of the Cog', 'Temple of the Blok']),
  Status: new Set(['Reveal 1']),
};
function noteTraitObservations(traits, tokenId) {
  for (const t of traits || []) {
    const type = t.trait_type;
    if (!type) continue;
    const val = String(t.value);
    if (!seenTraitValues[type]) {
      seenTraitValues[type] = new Set([val]);
      const msg = `🆕 НОВИЙ trait_type "${type}" = "${val}" (token #${tokenId}) — можливо почався РЕВІЛ. Звір назву поля з archetype-правилами!`;
      console.log('[reveal-watch]', msg);
      logEvent({ type: 'config', message: msg });
      continue;
    }
    if (!seenTraitValues[type].has(val)) {
      seenTraitValues[type].add(val);
      // Reveal already confirmed live — a new Archetype/Status VALUE showing
      // up is just the next common trait rolling in, not a signal worth an
      // activity-log entry (was reading as a false "something new!" alert on
      // the dashboard, easy to mistake for something rare). Console-only now,
      // still visible in the process logs if useful for debugging.
      if (/archetype|class|role|character/i.test(type) || type.toLowerCase() === 'status') {
        console.log('[reveal-watch]', `${type} = "${val}" вперше побачено (token #${tokenId})`);
      }
    }
  }
}

// Returns { ok, reason, ceilingEth }.
//  - Normal rules: price must be under BOTH the per-rule maxPriceEth AND the
//    collection floor + floorTolerancePct.
//  - Archetype rules (reveal snipes): a genuinely rare Archetype trades at a
//    large multiple of the *collection* floor, so gating on collection-floor
//    tolerance would make these rules only ever fire on an accidental
//    underpricing. Gate on maxPriceEth ONLY — that per-rule number is the
//    deliberate ceiling the person set for that specific pull.
function priceIsAcceptable(rule, priceEth) {
  if (priceEth > rule.maxPriceEth) {
    return { ok: false, reason: `дорожче за стелю правила (max ${rule.maxPriceEth} ETH)`, ceilingEth: null };
  }
  if (rule.archetypeSnipe) {
    return { ok: true, reason: null, ceilingEth: null };
  }
  if (currentFloorEth == null) return { ok: true, reason: null, ceilingEth: null };
  const ceilingEth = currentFloorEth * (1 + rule.floorTolerancePct / 100);
  if (priceEth > ceilingEth) {
    return { ok: false, reason: `дорожче за floor+${rule.floorTolerancePct}% (${ceilingEth.toFixed(4)} ETH)`, ceilingEth };
  }
  return { ok: true, reason: null, ceilingEth };
}

async function attemptBuy(rule, orderHash, tokenId, priceEth, protocolAddress, boughtTraits) {
  if (config.dryRun) {
    // Diagnostic-only: fetch the real order via getOrderByHash (read-only,
    // costs nothing, sends no transaction) so we can inspect its shape while
    // hunting the "Cannot read properties of undefined (reading 'address')"
    // bug — but stop before fulfillOrder so no real purchase can happen.
    try {
      console.log(`[attemptBuy DRYRUN-DIAG] orderHash=${orderHash} protocolAddress=${protocolAddress}`);
      const order = await openseaSDK.api.getOrderByHash(
        orderHash,
        protocolAddress,
        Chain.Mainnet
      );
      console.log('[attemptBuy DRYRUN-DIAG RAW ORDER]', JSON.stringify(order, null, 2));
    } catch (err) {
      console.error('[attemptBuy DRYRUN-DIAG ERROR fetching order]', err);
    }
    logEvent({ type: 'dryrun', tokenId, priceEth, rule: rule.id, message: 'DRY RUN — would have bought, no tx sent' });
    return;
  }
  logEvent({ type: 'attempt', tokenId, priceEth, rule: rule.id });

  // Ethereum blocks land on average ~12s apart, but with real variance (can be
  // 1-15s+). A listing's on-chain startTime is set to its creation moment,
  // but eth_estimateGas evaluates against the latest mined block's timestamp —
  // so a snipe fired within the same block window as the listing can revert
  // with Seaport's InvalidTime error even though the listing is already
  // "live" by wall-clock time. Poll frequently rather than waiting one big
  // fixed delay, so we catch the next block as soon as it lands instead of
  // sitting idle and losing the race to a competitor.
  const INVALID_TIME_SELECTOR = '0x21ccfeb7';
  const MAX_INVALID_TIME_RETRIES = 12;
  const RETRY_DELAY_MS = 1000;

  // CRITICAL: the SDK's fulfillOrder() resolves once the transaction is MINED
  // — it never checks whether it actually succeeded. ethers' own
  // waitForTransaction() (which the SDK calls internally) resolves the same
  // way for a reverted tx as for a confirmed one. A snipe that loses the race
  // (someone else's transaction fills the order first) reverts on-chain, but
  // fulfillOrder returns normally as if we'd bought it — so without checking
  // the receipt ourselves we'd log "success" for a purchase that never
  // happened, and go on to auto-relist / archetype-hold a token we don't
  // actually own. Confirmed on-chain 2026-09-11: token #575's "successful"
  // buy had receipt.status=0, three blocks after a competitor's tx that
  // actually won it.
  async function fulfillAndVerify(sdk, order) {
    const tx = await sdk.fulfillOrder({ order, accountAddress: wallet.address });
    let receipt = await provider.getTransactionReceipt(tx);
    if (!receipt) {
      // Rare: this RPC hasn't indexed the receipt yet even though
      // fulfillOrder's internal wait already resolved. One short beat before
      // trusting a null read as "unknown" rather than silently assuming success.
      await new Promise((r) => setTimeout(r, 1500));
      receipt = await provider.getTransactionReceipt(tx);
    }
    return { order, tx, reverted: receipt != null && receipt.status === 0 };
  }

  async function onConfirmedPurchase(order, tx, message) {
    logEvent({ type: 'success', tokenId, priceEth, rule: rule.id, tx, message });
    if (rule.archetypeSnipe && config.archetypeHoldMode) {
      logEvent({
        type: 'config',
        message: `Token #${tokenId}: рідкісний пул (${rule.trait_type}=${rule.value}) — тримаємо, авто-релістинг пропущено (archetype hold mode)`,
      });
    } else {
      // Fire-and-forget: don't block further sniping on the floor-scan/relist
      // work, which can take a while (paginated scan + trait verification).
      startAutoRelist(rule, tokenId, order.asset?.contract, boughtTraits, priceEth).catch((err) => {
        console.error('[startAutoRelist ERROR]', err);
        logEvent({ type: 'error', message: `Auto-relist failed for token #${tokenId}: ${err.message}` });
      });
    }
  }

  // Not an InvalidTime revert (thrown or a mined-but-failed transaction) —
  // most likely someone else's transaction already filled this order. Take
  // ONE aggressive-gas shot (AGGRESSIVE_GAS_BOOST_PCT over current base fee)
  // before giving up, in case theirs hasn't landed yet. Only once — not every
  // attempt, so we're not routinely overpaying on lots we were simply too
  // late for. Called from exactly two places below, both of which `return`
  // right after, so it only ever runs once per attemptBuy call.
  async function tryAggressiveGas(order) {
    logEvent({
      type: 'retry',
      tokenId, priceEth, rule: rule.id,
      message: `Звичайний газ не встиг — одна спроба з підвищеним газом (+${AGGRESSIVE_GAS_BOOST_PCT}% від базового)`,
    });
    try {
      const { tx, reverted } = await fulfillAndVerify(openseaSDKAggressive, order);
      if (reverted) {
        logEvent({ type: 'failed', tokenId, priceEth, rule: rule.id, message: 'Навіть з підвищеним газом не встигли — транзакція відкотилась (лот уже розібрали)' });
        return;
      }
      await onConfirmedPurchase(order, tx, `Куплено з підвищеним газом (+${AGGRESSIVE_GAS_BOOST_PCT}%)`);
    } catch (aggressiveErr) {
      console.error('[attemptBuy AGGRESSIVE ERROR]', aggressiveErr);
      logEvent({ type: 'failed', tokenId, priceEth, rule: rule.id, message: `Навіть з підвищеним газом не встигли: ${aggressiveErr.message}` });
    }
  }

  // Fetched ONCE, reused across every InvalidTime retry — the order's price/
  // signature/deadline don't change while we wait for a later block, so
  // re-fetching it from the OpenSea API on every retry was a full extra
  // network round-trip per attempt, purely wasted latency in exactly the
  // race where every millisecond counts.
  let order;
  try {
    order = await openseaSDK.api.getOrderByHash(orderHash, protocolAddress, Chain.Mainnet);
  } catch (err) {
    logEvent({ type: 'failed', tokenId, priceEth, rule: rule.id, message: `Не вдалось отримати ордер: ${err.message}` });
    return;
  }

  for (let attemptNum = 0; attemptNum <= MAX_INVALID_TIME_RETRIES; attemptNum++) {
    try {
      console.log(`[attemptBuy] orderHash=${orderHash} protocolAddress=${protocolAddress} attempt=${attemptNum + 1}`);
      const { tx, reverted } = await fulfillAndVerify(openseaSDKBoosted, order);
      if (reverted) {
        console.log(`[attemptBuy] tx ${tx} mined but REVERTED (order almost certainly already filled by someone else)`);
        await tryAggressiveGas(order);
        return;
      }
      await onConfirmedPurchase(order, tx);
      return;
    } catch (err) {
      console.error(`[attemptBuy ERROR] attempt=${attemptNum + 1}`, err);
      const isInvalidTime = typeof err?.data === 'string' && err.data.startsWith(INVALID_TIME_SELECTOR);
      if (isInvalidTime && attemptNum < MAX_INVALID_TIME_RETRIES) {
        logEvent({
          type: 'retry',
          tokenId, priceEth, rule: rule.id,
          message: `InvalidTime revert (listing not yet valid on latest block) — retrying in ${RETRY_DELAY_MS / 1000}s (attempt ${attemptNum + 1}/${MAX_INVALID_TIME_RETRIES + 1})`,
        });
        await new Promise((resolve) => setTimeout(resolve, RETRY_DELAY_MS));
        continue;
      }

      // Either a non-InvalidTime error, or InvalidTime retries exhausted —
      // one aggressive-gas shot either way.
      await tryAggressiveGas(order);
      return;
    }
  }
}

// ---------- OpenSea stream ----------
const streamClient = new OpenSeaStreamClient({
  token: OPENSEA_API_KEY,
  connectOptions: { transport: WebSocket },
});

streamClient.onItemListed(COLLECTION_SLUG, async (event) => {
  try {
    const payload = event.payload;
    const debugTokenId = payload.item?.nft_id?.split('/').pop();
    console.log(`[item_listed] received: token=${debugTokenId} price=${payload.base_price} order=${payload.order_hash}`);

    if (!global.__loggedItemListedOnce) {
      global.__loggedItemListedOnce = true;
      console.log('[item_listed RAW PAYLOAD]', JSON.stringify(payload, null, 2));
    }

    console.log(`[item_listed] config.enabled=${config.enabled} rules.length=${config.rules.length}`);
    if (!config.enabled) return;

    const activeRules = config.rules.filter((r) => r.enabled);
    if (!activeRules.length) {
      console.log('[item_listed] no enabled rules — skipping');
      return;
    }

    const orderHash = payload.order_hash;
    if (!orderHash || seenListingHashes.has(orderHash)) {
      console.log(`[item_listed] already seen or missing order_hash — skipping (order=${orderHash})`);
      return;
    }
    seenListingHashes.add(orderHash);
    // Keep memory bounded on long runs (pollListings, which used to do this, is
    // disabled now, so the stream path has to). Old hashes are for long-gone
    // listings; dropping them risks at worst re-evaluating a stale listing,
    // which the price/trait checks handle safely.
    if (seenListingHashes.size > 20000) seenListingHashes.clear();

    const nftIdParts = payload.item?.nft_id?.split('/') || [];
    const contract = nftIdParts[1];
    const tokenId = nftIdParts[2];
    if (!contract || !tokenId) {
      console.log('[item_listed] could not parse contract/tokenId from nft_id:', payload.item?.nft_id);
      return;
    }

    // Only ETH / WETH listings. A listing priced in some random ERC-20 would
    // give a meaningless priceEth (wrong token's decimals/value) that could
    // slip under a rule's maxPriceEth, and fulfilling it would need that token
    // anyway. Native ETH listings carry no payment_token address.
    const payToken = payload.payment_token || {};
    const paySymbol = String(payToken.symbol || '').toUpperCase();
    const payAddr = String(payToken.address || '').toLowerCase();
    const isEthLike =
      paySymbol === '' || paySymbol === 'ETH' || paySymbol === 'WETH' ||
      payAddr === '' ||
      payAddr === '0x0000000000000000000000000000000000000000' ||
      payAddr === WETH_ADDRESS.toLowerCase();
    if (!isEthLike) {
      console.log(`[item_listed] token=${tokenId} priced in ${paySymbol || payAddr} — not ETH/WETH, skipping`);
      return;
    }

    const priceEth = Number(
      ethers.formatUnits(payload.base_price, payload.payment_token?.decimals ?? 18)
    );

    // This is now the PRIMARY, fast detection path: the stream event fires the
    // instant a listing appears, so we only ever check the ONE token that was
    // just listed — no scanning through hundreds of old listings. The item_listed
    // payload itself has no trait data (confirmed null), so fetch it fresh, just
    // for this token.
    const pseudoListing = { asset: { contract, identifier: tokenId }, order_hash: orderHash };
    const { ok, traits } = await fetchNftTraits(pseudoListing);
    console.log(`[item_listed] token=${tokenId} fetchNftTraits ok=${ok} traits=${JSON.stringify(traits)}`);
    if (!ok) return;
    noteTraitObservations(traits, tokenId);

    let matchedAny = false;
    for (const rule of activeRules) {
      const matches = ruleMatchesTraits(rule, traits);
      if (matches) {
        matchedAny = true;
        await evaluateAndMaybeBuy(rule, pseudoListing, orderHash, tokenId, priceEth, payload.protocol_address, traits);
        break;
      }
    }
    if (!matchedAny) {
      console.log(`[item_listed] token=${tokenId} — traits didn't match any of ${activeRules.length} active rules`);
    }
  } catch (err) {
    console.log('[item_listed] HANDLER THREW AN EXCEPTION:', err.stack || err.message);
  }
});

console.log(`Listening for listings on "${COLLECTION_SLUG}"`);

setInterval(() => {
  logEvent({
    type: 'heartbeat',
    message: `Моніторинг активний — слухаю лістинги та офери на "${COLLECTION_SLUG}" (gas boost +${GAS_BOOST_PCT}%)`,
  });
}, 60_000);
logEvent({ type: 'heartbeat', message: `Бот запущено, моніторинг активний (gas boost +${GAS_BOOST_PCT}%)` });

// Auto-offers expire after OFFER_DURATION_SECONDS — renew them a bit before
// that so an active auto-offer never silently disappears from OpenSea
// without you knowing (the dashboard would otherwise still say "активний").
async function renewExpiringOffers() {
  const nowSec = Math.round(Date.now() / 1000);
  const RENEW_WINDOW_SECONDS = 120; // renew if expiring within the next 2 minutes
  for (const rule of config.autoOffers) {
    if (!rule.enabled || rule.status !== 'active') continue;
    if (!rule.expirationTime || rule.expirationTime - nowSec > RENEW_WINDOW_SECONDS) continue;
    const priceEth = rule.currentPriceEth ?? rule.startPriceEth;
    logEvent({ type: 'config', message: `${rule.trait_type}=${rule.value}: офер скоро протухне — автопродовжую` });
    await cancelAutoOfferOrder(rule);
    await placeAutoOffer(rule, priceEth);
  }
}
setInterval(renewExpiringOffers, 30_000);

// ---------- auto trait offers (bidding war logic) ----------
async function placeAutoOffer(rule, priceEth) {
  if (!(await hasEnoughWeth(priceEth))) {
    rule.status = 'insufficient_weth';
    logEvent({
      type: 'error',
      message: `${rule.trait_type}=${rule.value}: not enough WETH to bid ${priceEth} ETH`,
    });
    await saveConfig();
    return false;
  }
  try {
    const expirationTime = Math.round(Date.now() / 1000) + OFFER_DURATION_SECONDS;
    const offer = await openseaSDK.createCollectionOffer({
      collectionSlug: COLLECTION_SLUG,
      accountAddress: wallet.address,
      amount: priceEth,
      quantity: 1,
      traitType: rule.trait_type,
      traitValue: rule.value,
      expirationTime,
    });
    if (!global.__loggedOfferShapeOnce) {
      global.__loggedOfferShapeOnce = true;
      console.log('[createCollectionOffer RETURN SHAPE]', JSON.stringify(offer, null, 2));
    }
    rule.currentPriceEth = priceEth;
    rule.currentOrderHash = offer.orderHash || offer.order_hash;
    rule.protocolAddress = offer.protocolAddress || offer.protocol_data?.protocol_address || offer.protocol_address;
    rule.expirationTime = expirationTime;
    rule.status = 'active';
    await saveConfig();
    if (!rule.currentOrderHash || !rule.protocolAddress) {
      console.log(`[placeAutoOffer WARNING] could not extract orderHash/protocolAddress from response — cancellation of this offer will fail. orderHash=${rule.currentOrderHash} protocolAddress=${rule.protocolAddress}`);
    }
    return true;
  } catch (err) {
    rule.status = 'error';
    rule.lastError = err.message;
    await saveConfig();
    logEvent({ type: 'error', message: `Offer placement failed (${rule.trait_type}=${rule.value}): ${err.message}` });
    return false;
  }
}

async function cancelAutoOfferOrder(rule) {
  if (!rule.currentOrderHash || !rule.protocolAddress) {
    console.log(`[cancelAutoOfferOrder] SKIPPED — missing orderHash or protocolAddress on rule ${rule.id} (orderHash=${rule.currentOrderHash}, protocolAddress=${rule.protocolAddress})`);
    return;
  }
  try {
    await openseaSDK.offchainCancelOrder(rule.protocolAddress, rule.currentOrderHash, Chain.Mainnet);
    console.log(`[cancelAutoOfferOrder] cancelled order ${rule.currentOrderHash} for ${rule.trait_type}=${rule.value}`);
  } catch (err) {
    // Order may already be filled, expired, or cancelled — not fatal, we're about to replace it anyway
    console.log(`[cancelAutoOfferOrder] FAILED for order ${rule.currentOrderHash}: ${err.message}`);
    logEvent({ type: 'error', message: `Off-chain cancel failed for ${rule.trait_type}=${rule.value}: ${err.message}` });
  }
}

// ---------- auto-relist bought NFTs at their trait floor ----------
// After a successful snipe, we want to immediately list the NFT back for
// sale at the FLOOR PRICE OF ITS SPECIFIC TRAIT (not the whole collection —
// there's no ready-made API for that, so we scan the live order book the
// same way the sniper itself verifies traits: never trust the server-side
// `string_traits` filter, always confirm via fetchNftTraits per listing).
// The listing is renewed every ~30 min at a freshly recomputed floor, same
// pattern as renewExpiringOffers() for auto-offers.
// `criteria` is an array of {trait_type, value} pairs — ALL must match for a
// listing to count (e.g. Era=Modern AND Faction=Temple of the Blok), since
// different Era/Faction combinations within the same collection have very
// different floors (confirmed on OpenSea: "Temple of the Blok" alone floors
// at 0.149, but "Temple of the Blok" + "Modern" floors at 0.1558 — matching
// on Faction alone would badly undervalue or overvalue the relist price).
// `excludeTokenId` (optional) skips a specific token from consideration —
// ALWAYS pass the token being relisted here. Without this, if that token
// already has an active listing (e.g. from a previous relist cycle, or a
// stray duplicate from manual testing), the scan would treat our own
// listing as "the competition", undercut it by RELIST_UNDERCUT_PCT, and
// spiral the price down against ourselves on every renewal.
async function computeTraitFloor(criteria, excludeTokenId) {
  let cursor = null;
  let pagesFetched = 0;
  const MAX_PAGES = 10; // 10 x 200 = up to 2000 listings scanned per computation
  let floorEth = null;
  let rateLimitRetries = 0;

  do {
    const url =
      `https://api.opensea.io/api/v2/listings/collection/${COLLECTION_SLUG}/all?limit=200` +
      (cursor ? `&next=${encodeURIComponent(cursor)}` : '');
    const r = await fetch(url, { headers: { 'x-api-key': OPENSEA_API_KEY } });

    if (r.status === 429) {
      rateLimitRetries++;
      if (rateLimitRetries > 3) {
        logEvent({ type: 'error', message: `computeTraitFloor(${criteria.map((c) => `${c.trait_type}=${c.value}`).join(' & ')}): rate limited too many times, stopping with partial data` });
        break;
      }
      await sleep(5000);
      continue; // retry same page/cursor
    }
    if (!r.ok) {
      logEvent({ type: 'error', message: `computeTraitFloor(${criteria.map((c) => `${c.trait_type}=${c.value}`).join(' & ')}): HTTP ${r.status}` });
      break;
    }

    const data = await r.json();
    const listings = data?.listings || [];
    pagesFetched++;

    for (const listing of listings) {
      if (excludeTokenId != null && String(listing.asset?.identifier) === String(excludeTokenId)) continue;

      const rawAmount = listing.price?.current?.value;
      const decimals = listing.price?.current?.decimals ?? 18;
      if (rawAmount == null) continue;
      const priceEth = Number(ethers.formatUnits(rawAmount, decimals));

      // Once we've confirmed a floor, no need to verify listings priced
      // higher than it — they can't lower the floor either way. This is
      // safe even though the API's listing order isn't reliable (a known,
      // separately-confirmed quirk of this endpoint — see fetchNftTraits
      // callers elsewhere): we're not relying on ordering, just skipping
      // pointless trait-verification calls for listings that can't win.
      if (floorEth !== null && priceEth >= floorEth) continue;

      await sleep(250); // stay under OpenSea's rate limit, same pacing as pollListings
      const { ok, traits } = await fetchNftTraits(listing);
      if (!ok) continue; // couldn't confirm — never use unverified data for a floor calculation

      const matchesAll = criteria.every((c) =>
        traits.some((t) => t.trait_type === c.trait_type && t.value === c.value)
      );
      if (matchesAll) {
        floorEth = priceEth;
      }
    }

    cursor = data?.next || null;
  } while (cursor && pagesFetched < MAX_PAGES);

  return floorEth;
}

// ---------- per-rule live floor cache (for the dashboard, not for pricing) ----------
// computeTraitFloor() is expensive — up to 2000 listings scanned with a
// verification call + 250ms pacing per candidate — so it can't run on every
// dashboard poll (every 3s) for every rule without hammering OpenSea's API.
// Instead, refresh all of them together on a slow interval and let the
// dashboard just read the last cached number. Purely informational (shown on
// the rule cards so a person can eyeball "is my maxPrice anywhere close to
// reality") — never used by the bot's own buy/price logic.
let ruleFloorCache = {}; // ruleId -> { floorEth, checkedAt }
let refreshingRuleFloors = false;
// `fast`: run with a few workers pulling from a shared queue instead of one
// at a time. Used ONLY for the one-off startup sweep, so the dashboard isn't
// staring at "ще не порахований" on every card for 10+ minutes after a
// restart. Recurring (interval) sweeps stay fully sequential — steady-state
// there's no rush, and it's the gentler request pattern for OpenSea's API.
async function refreshRuleFloors(fast = false, only = null) {
  if (refreshingRuleFloors) return; // don't overlap a slow sweep with the next tick
  refreshingRuleFloors = true;
  try {
    const candidates = config.rules.filter(
      (r) =>
        r.enabled &&
        Array.isArray(r.criteria) &&
        r.criteria.length &&
        (r.archetypeSnipe || r.archetypeMidTier) &&
        (only == null || (only === 'midtier' ? r.archetypeMidTier : r.archetypeSnipe))
    );
    let next = 0;
    async function worker() {
      while (next < candidates.length) {
        const rule = candidates[next++];
        try {
          const floorEth = await computeTraitFloor(rule.criteria);
          ruleFloorCache[rule.id] = { floorEth, checkedAt: new Date().toISOString() };
        } catch (err) {
          console.error(`[refreshRuleFloors] failed for ${rule.id}:`, err.message);
        }
      }
    }
    const workerCount = fast ? Math.min(4, candidates.length) : 1;
    await Promise.all(Array.from({ length: workerCount }, worker));
  } finally {
    refreshingRuleFloors = false;
  }
}
setInterval(() => refreshRuleFloors(false), 5 * 60_000); // every 5 min, sequential — see cost note above
refreshRuleFloors(true); // one-off fast startup sweep, don't wait for the first interval

async function placeRelisting(entry, floorEth) {
  // List slightly below the computed floor so we're the cheapest matching
  // option and sell first, rather than sitting exactly at floor alongside
  // whichever listing we used to compute it.
  const undercutPriceEth = floorEth * (1 - RELIST_UNDERCUT_PCT / 100);

  // Never go below break-even + minimum margin, no matter how low the
  // floor-based undercut price would otherwise be. Only enforced when we
  // actually know what this token cost (real snipes always do; manual
  // /api/test-relist calls on a token bought before this feature existed
  // may not — in that case there's nothing to protect against, so skip it).
  let priceEth = undercutPriceEth;
  let flooredByMinimum = false;
  if (entry.purchasePriceEth != null) {
    const minPriceEth = entry.purchasePriceEth * (1 + (RELIST_FEES_PCT + RELIST_MIN_MARGIN_PCT) / 100);
    if (undercutPriceEth < minPriceEth) {
      priceEth = minPriceEth;
      flooredByMinimum = true;
    }
  }

  // Round to 6 decimal places before sending to the SDK — computeTraitFloor's
  // price comes from Number(ethers.formatUnits(...)) which can carry
  // floating-point noise (e.g. 0.15580000000000003). Same rounding convention
  // used elsewhere in this file for prices (see handlePotentialOutbid).
  const roundedPriceEth = Math.round(priceEth * 1e6) / 1e6;
  try {
    const expirationTime = Math.round(Date.now() / 1000) + RELIST_DURATION_SECONDS;
    const listing = await openseaSDK.createListing({
      asset: {
        tokenId: entry.tokenId,
        tokenAddress: entry.contractAddress,
      },
      accountAddress: wallet.address,
      amount: roundedPriceEth,
      expirationTime,
    });
    if (!global.__loggedListingShapeOnce) {
      global.__loggedListingShapeOnce = true;
      console.log('[createListing RETURN SHAPE]', JSON.stringify(listing, null, 2));
    }
    entry.currentPriceEth = roundedPriceEth;
    entry.currentOrderHash = listing.orderHash || listing.order_hash;
    entry.protocolAddress = listing.protocolAddress || listing.protocol_data?.protocol_address || listing.protocol_address;
    entry.expirationTime = expirationTime;
    entry.status = 'active';
    entry.lastError = null;
    await saveConfig();
    logEvent({
      type: 'relist',
      tokenId: entry.tokenId,
      priceEth: roundedPriceEth,
      message: flooredByMinimum
        ? `Token #${entry.tokenId}: флор ринку (${floorEth} ETH) нижче за мінімальну ціну беззбитковості — релістнуто по мінімуму ${roundedPriceEth} ETH (купівля ${entry.purchasePriceEth} ETH + ${RELIST_FEES_PCT}% комісій + ${RELIST_MIN_MARGIN_PCT}% профіту)`
        : `Token #${entry.tokenId}: релістнуто по флору-${RELIST_UNDERCUT_PCT}% (${entry.criteria.map((c) => `${c.trait_type}=${c.value}`).join(' & ')}, флор ${floorEth} ETH) — ${roundedPriceEth} ETH`,
    });
    if (!entry.currentOrderHash || !entry.protocolAddress) {
      console.log(`[placeRelisting WARNING] could not extract orderHash/protocolAddress from response — cancellation of this listing will fail. orderHash=${entry.currentOrderHash} protocolAddress=${entry.protocolAddress}`);
    }
    return true;
  } catch (err) {
    entry.status = 'error';
    entry.lastError = err.message;
    await saveConfig();
    console.error('[placeRelisting ERROR]', err);
    logEvent({ type: 'error', message: `Relist failed for token #${entry.tokenId} (${entry.criteria.map((c) => `${c.trait_type}=${c.value}`).join(' & ')}): ${err.message}` });
    return false;
  }
}

async function cancelRelistingOrder(entry) {
  if (!entry.currentOrderHash || !entry.protocolAddress) {
    console.log(`[cancelRelistingOrder] SKIPPED — missing orderHash or protocolAddress for token #${entry.tokenId}`);
    return;
  }
  try {
    await openseaSDK.offchainCancelOrder(entry.protocolAddress, entry.currentOrderHash, Chain.Mainnet);
    console.log(`[cancelRelistingOrder] cancelled order ${entry.currentOrderHash} for token #${entry.tokenId}`);
  } catch (err) {
    // Listing may already be filled, expired, or cancelled — not fatal, we're about to replace it anyway
    console.log(`[cancelRelistingOrder] FAILED for order ${entry.currentOrderHash}: ${err.message}`);
    logEvent({ type: 'error', message: `Off-chain cancel failed for relisted token #${entry.tokenId}: ${err.message}` });
  }
}

// Relistings expire after RELIST_DURATION_SECONDS — renew them a bit before
// that, recomputing the trait floor fresh each time (the market moves, so a
// 30-min-old floor price could already be stale).
async function renewExpiringRelistings() {
  if (!config.autoRelistEnabled) return;

  // Cleanup pass: collapse any duplicate active entries for the same token
  // (leftover from before the create-time dedup guard existed, or any other
  // way the array ended up with more than one 'active' entry per token) down
  // to a single canonical one. Without this, every entry independently gets
  // renewed on its own schedule below — producing several real, slightly
  // different-priced listings for the same NFT stacking up over time.
  const byToken = new Map();
  for (const entry of config.autoRelistings) {
    if (entry.status !== 'active') continue;
    if (!byToken.has(entry.tokenId)) byToken.set(entry.tokenId, []);
    byToken.get(entry.tokenId).push(entry);
  }
  let cleanedUp = false;
  for (const [tokenId, entries] of byToken) {
    if (entries.length <= 1) continue;
    // Keep the one with the latest expirationTime (most recently placed), cancel the rest.
    entries.sort((a, b) => (b.expirationTime ?? 0) - (a.expirationTime ?? 0));
    const [keep, ...duplicates] = entries;
    logEvent({
      type: 'error',
      message: `Token #${tokenId}: знайдено ${entries.length} активних дублікатів лістингу — залишаю один, скасовую решту`,
    });
    for (const dup of duplicates) {
      await cancelRelistingOrder(dup);
      dup.status = 'superseded';
      dup.lastError = 'duplicate — cleaned up by renewExpiringRelistings';
    }
    cleanedUp = true;
  }
  if (cleanedUp) await saveConfig();

  const nowSec = Math.round(Date.now() / 1000);
  const RENEW_WINDOW_SECONDS = 120; // renew if expiring within the next 2 minutes
  for (const entry of config.autoRelistings) {
    if (entry.status !== 'active') continue;
    if (!entry.expirationTime || entry.expirationTime - nowSec > RENEW_WINDOW_SECONDS) continue;

    const criteriaLabel = entry.criteria.map((c) => `${c.trait_type}=${c.value}`).join(' & ');

    // Recompute the floor FIRST, and only cancel + replace the live listing if
    // that succeeds. Previously the old listing was cancelled BEFORE the
    // recompute, so a transient failure (API hiccup, or a genuinely thin
    // market for this Era+trait in that moment — very possible right after the
    // reveal) would pull the NFT's only listing and leave it unlisted, stuck
    // in status 'error' forever with no retry.
    const freshFloor = await computeTraitFloor(entry.criteria, entry.tokenId);
    if (freshFloor == null) {
      logEvent({
        type: 'error',
        message: `Token #${entry.tokenId}: не знайдено лістингів (${criteriaLabel}) для перерахунку флору — лишаю поточний лістинг, ще раз спробую скоро`,
      });
      // Keep it 'active' and nudge the retry ~5 min out so we don't hammer
      // every 30s tick. The current OpenSea listing may lapse in the meantime;
      // placeRelisting on a later cycle will put a fresh one up regardless.
      entry.expirationTime = nowSec + 300;
      entry.lastError = 'очікую порівнянні лістинги для перерахунку флору';
      await saveConfig();
      continue;
    }

    logEvent({ type: 'config', message: `Token #${entry.tokenId}: лістинг скоро протухне — оновлюю по актуальному флору (${criteriaLabel})` });
    await cancelRelistingOrder(entry);
    await placeRelisting(entry, freshFloor);
  }
}
setInterval(renewExpiringRelistings, 30_000);

// Called right after a successful snipe. Computes the current floor matching
// the bought NFT's Era AND Faction together (not just the single trait that
// triggered the snipe rule) — different Era/Faction combinations within the
// same collection floor very differently (e.g. on OpenSea, "Temple of the
// Blok" alone floors at 0.149 ETH, but "Temple of the Blok" + "Modern"
// floors at 0.1558 ETH — matching on Faction alone would misprice the
// relist). Falls back to Faction-only if the bought NFT's traits somehow
// don't include an Era value.
async function startAutoRelist(rule, tokenId, contractAddress, boughtTraits, purchasePriceEth) {
  if (!config.autoRelistEnabled) {
    logEvent({ type: 'config', message: `Token #${tokenId}: авто-релістинг вимкнено в налаштуваннях — пропускаю` });
    return;
  }
  if (!contractAddress) {
    logEvent({ type: 'error', message: `Token #${tokenId}: не вдалось визначити адресу контракту для авто-релістингу` });
    return;
  }

  // Guard against duplicate listings (e.g. re-triggering this for a token
  // that already has an active bot-created listing, whether from a real
  // prior cycle or repeated manual /api/test-relist calls): cancel the old
  // one first instead of stacking a second listing on top of it.
  const existing = config.autoRelistings.find((e) => e.tokenId === String(tokenId) && e.status === 'active');
  if (existing) {
    logEvent({ type: 'config', message: `Token #${tokenId}: вже є активний бот-лістинг — скасовую перед повторним релістингом` });
    await cancelRelistingOrder(existing);
    existing.status = 'superseded';
    await saveConfig();
  }

  const eraTrait = (boughtTraits || []).find((t) => t.trait_type === 'Era');
  const criteria = [{ trait_type: rule.trait_type, value: rule.value }];
  if (eraTrait?.value != null) {
    criteria.unshift({ trait_type: 'Era', value: eraTrait.value });
  }
  const criteriaLabel = criteria.map((c) => `${c.trait_type}=${c.value}`).join(' & ');

  logEvent({ type: 'config', message: `Token #${tokenId}: рахую флор (${criteriaLabel}) для авто-релістингу` });
  const floorEth = await computeTraitFloor(criteria, tokenId);
  if (floorEth == null) {
    logEvent({
      type: 'error',
      message: `Token #${tokenId}: не знайдено активних лістингів (${criteriaLabel}) — авто-релістинг пропущено`,
    });
    return;
  }
  const entry = {
    id: `relist_${tokenId}_${Date.now()}`,
    tokenId: String(tokenId),
    contractAddress,
    criteria,
    purchasePriceEth: purchasePriceEth ?? null,
    status: 'pending',
  };
  config.autoRelistings.push(entry);
  await saveConfig();
  await placeRelisting(entry, floorEth);
}

async function handlePotentialOutbid(rule, competitorPriceEth, source) {
  if (rule.currentPriceEth != null && competitorPriceEth <= rule.currentPriceEth) return;

  const newPrice = Math.round((competitorPriceEth + rule.minIncrementEth) * 1e6) / 1e6;

  if (newPrice > rule.ceilingEth) {
    if (rule.status === 'at_ceiling') return; // already flagged, don't spam the log every poll
    rule.status = 'at_ceiling';
    await saveConfig();
    logEvent({
      type: 'ceiling_reached',
      message: `${rule.trait_type}=${rule.value}: outbid at ${competitorPriceEth} ETH, needed ${newPrice} ETH but ceiling is ${rule.ceilingEth} ETH — bot stopped rebidding [${source}]`,
    });
    return;
  }

  logEvent({
    type: 'outbid',
    message: `${rule.trait_type}=${rule.value}: outbid at ${competitorPriceEth} ETH — rebidding to ${newPrice} ETH [${source}]`,
  });

  await cancelAutoOfferOrder(rule);
  const success = await placeAutoOffer(rule, newPrice);
  if (success) {
    logEvent({
      type: 'rebid',
      message: `${rule.trait_type}=${rule.value}: new offer placed at ${newPrice} ETH [${source}]`,
    });
  }
}

// Primary, reliable mechanism: poll OpenSea's REST API for the current best
// offer on each trait we're bidding on. This uses the exact same endpoint
// already confirmed working by the dashboard's "перевірити ставку" feature,
// unlike the Stream API's trait_offer event which isn't confirmed to fire
// reliably on this client version.
// Extracts the PER-UNIT price in ETH from an OpenSea v2 offer object.
// Criteria/trait offers can have quantity > 1 (bidding on several matching
// NFTs at once) — in that case the raw amount is the TOTAL for the whole
// order, not the price for a single item, so we divide it out here.
function extractOfferUnitPriceEth(offer) {
  const rawAmount = offer.price?.value ?? offer.protocol_data?.parameters?.offer?.[0]?.startAmount;
  if (rawAmount == null) return null;
  const decimals = offer.price?.decimals ?? 18;
  const totalEth = Number(ethers.formatUnits(rawAmount, decimals));
  const quantity = Number(offer.remaining_quantity ?? offer.quantity) || 1;
  return quantity > 1 ? totalEth / quantity : totalEth;
}

function extractOfferMaker(offer) {
  return (offer.maker?.address || offer.protocol_data?.parameters?.offerer || '').toLowerCase();
}

// Live snapshot (not a history log) of the top 3 active offers per rule,
// sorted highest price first, one entry per bidder. Replaced wholesale on
// every poll — old entries never linger or repeat.
const liveTopOffers = {}; // rule.id -> [{ priceEth, maker, isOwnOffer }]

async function pollTraitOffers() {
  for (const rule of config.autoOffers) {
    if (!rule.enabled || rule.status === 'at_ceiling') continue;
    try {
      const url = `https://api.opensea.io/api/v2/offers/collection/${COLLECTION_SLUG}/traits?type=${encodeURIComponent(rule.trait_type)}&value=${encodeURIComponent(rule.value)}`;
      const r = await fetch(url, { headers: { 'x-api-key': OPENSEA_API_KEY } });
      const data = await r.json();
      const offers = data?.offers || [];
      if (!offers.length) {
        liveTopOffers[rule.id] = [];
        continue;
      }
      if (!global.__loggedRawOffersOnce) {
        global.__loggedRawOffersOnce = true;
        console.log('[pollTraitOffers RAW SAMPLE — first 2 offers]', JSON.stringify(offers.slice(0, 2), null, 2));
      }

      // One entry per bidder (their best price), highest price first, top 3 only.
      const byMaker = new Map();
      for (const offer of offers) {
        const priceEth = extractOfferUnitPriceEth(offer);
        const maker = extractOfferMaker(offer);
        if (priceEth == null) continue;
        if (!byMaker.has(maker) || byMaker.get(maker) < priceEth) byMaker.set(maker, priceEth);
      }
      const ranked = [...byMaker.entries()]
        .map(([maker, priceEth]) => ({
          priceEth,
          maker,
          isOwnOffer: maker === wallet.address.toLowerCase(),
        }))
        .sort((a, b) => b.priceEth - a.priceEth)
        .slice(0, 3);

      liveTopOffers[rule.id] = ranked.map((o) => ({
        ...o,
        makerShort: o.isOwnOffer ? 'ти (бот)' : (o.maker ? o.maker.slice(0, 6) + '…' + o.maker.slice(-4) : 'невідомо'),
      }));

      const top = ranked[0];
      if (!top) continue;

      if (rule.highestSeenBidEth == null || top.priceEth > rule.highestSeenBidEth) {
        rule.highestSeenBidEth = top.priceEth;
        await saveConfig();
      }

      if (top.maker === wallet.address.toLowerCase()) continue; // we're already top, nothing to do

      await handlePotentialOutbid(rule, top.priceEth, 'poll');
    } catch (err) {
      logEvent({ type: 'error', message: `Trait-offer poll failed (${rule.trait_type}=${rule.value}): ${err.message}` });
    }
  }
}
setInterval(pollTraitOffers, 20_000);

// Same reliability concern as trait offers: the Stream API's item_listed event
// isn't confirmed to fire consistently on this client version, so poll OpenSea's
// REST "get all listings" endpoint (filterable by trait) as the primary,
// confirmed-working detection path. Faster interval than offers since winning
// a listing race is time-sensitive.
const seenListingHashes = new Set();

// Safety net: the `string_traits` filter on /listings/collection/.../all does
// NOT appear to actually filter results (confirmed — bot was offered a listing
// whose real trait didn't match). So before buying anything, verify the
// token's ACTUAL traits via its real NFT metadata. Slightly slower per
// candidate, but this runs only on listings that already look price-acceptable,
// and correctness matters more than shaving off this one check when real
// funds are on the line.
function sleep(ms) {
  return new Promise((resolve) => setTimeout(resolve, ms));
}

async function fetchNftTraits(listing, attempt = 1) {
  const contract = listing.asset?.contract;
  const tokenId = listing.asset?.identifier;
  if (!contract || !tokenId) {
    logEvent({ type: 'error', message: `Trait fetch skipped — missing contract/tokenId on listing (order ${listing.order_hash})` });
    return { ok: false, traits: [] };
  }
  const url = `https://api.opensea.io/api/v2/chain/ethereum/contract/${contract}/nfts/${tokenId}`;
  try {
    const r = await fetch(url, { headers: { 'x-api-key': OPENSEA_API_KEY } });

    if (!global.__loggedNftTraitCheckOnce) {
      global.__loggedNftTraitCheckOnce = true;
      console.log('[fetchNftTraits DEBUG] url:', url, 'status:', r.status);
    }

    if (r.status === 429 && attempt <= 3) {
      await sleep(1500 * attempt); // back off progressively: 1.5s, 3s, 4.5s
      return fetchNftTraits(listing, attempt + 1);
    }

    if (!r.ok) {
      const bodyText = await r.text().catch(() => '');
      logEvent({
        type: 'error',
        message: `Trait fetch failed for token #${tokenId}: HTTP ${r.status} — ${bodyText.slice(0, 200)}`,
      });
      return { ok: false, traits: [] };
    }

    const data = await r.json();
    const traits = data?.nft?.traits || [];

    if (!global.__loggedNftTraitDataOnce) {
      global.__loggedNftTraitDataOnce = true;
      console.log('[fetchNftTraits DEBUG] traits for token', tokenId, ':', JSON.stringify(traits));
    }

    return { ok: true, traits };
  } catch (err) {
    logEvent({ type: 'error', message: `Trait fetch request failed for token #${tokenId}: ${err.message}` });
    return { ok: false, traits: [] }; // fail closed — never buy if we couldn't confirm traits
  }
}

let listingsPollBackoffUntil = 0;
let listingsPollInFlight = false;

// Neither `string_traits` nor `order_by=created_date&order_direction=desc`
// turned out to be honored by this endpoint (confirmed empirically — filtered
// results included unrelated traits, and returned timestamps were not sorted
// at all). So we can't trust "give me the newest N" — instead we walk the
// FULL active listings order book via pagination every cycle, so nothing can
// be missed regardless of whatever order the API happens to return.
async function pollListings() {
  if (!config.enabled) return;
  if (Date.now() < listingsPollBackoffUntil) return;
  if (listingsPollInFlight) return; // don't overlap a slow full sweep with the next tick
  listingsPollInFlight = true;

  const activeRules = config.rules.filter((r) => r.enabled);
  if (!activeRules.length) {
    listingsPollInFlight = false;
    return;
  }

  try {
    let cursor = null;
    let pagesFetched = 0;
    const MAX_PAGES = 15; // safety cap — 15 x 200 = up to 3000 listings per full sweep

    do {
      const url =
        `https://api.opensea.io/api/v2/listings/collection/${COLLECTION_SLUG}/all?limit=200` +
        (cursor ? `&next=${encodeURIComponent(cursor)}` : '');
      const r = await fetch(url, { headers: { 'x-api-key': OPENSEA_API_KEY } });

      if (!global.__loggedListingsPollOnce) {
        global.__loggedListingsPollOnce = true;
        console.log('[pollListings DEBUG] url:', url, 'status:', r.status);
      }

      if (r.status === 429) {
        listingsPollBackoffUntil = Date.now() + 5_000;
        logEvent({ type: 'error', message: `OpenSea API rate limit hit (429) — pausing listing poll for 5s` });
        break;
      }
      if (!r.ok) {
        logEvent({ type: 'error', message: `Listings poll HTTP ${r.status}` });
        break;
      }

      const data = await r.json();
      const listings = data?.listings || [];
      pagesFetched++;

      for (const listing of listings) {
        const orderHash = listing.order_hash;
        if (!orderHash || seenListingHashes.has(orderHash)) continue;
        seenListingHashes.add(orderHash);

        const rawAmount = listing.price?.current?.value;
        const decimals = listing.price?.current?.decimals ?? 18;
        if (rawAmount == null) continue;
        const priceEth = Number(ethers.formatUnits(rawAmount, decimals));
        const tokenId =
          listing.asset?.identifier ??
          listing.protocol_data?.parameters?.offer?.[0]?.identifierOrCriteria ??
          'unknown';

        // Fetch this token's real traits ONCE, then check against every rule —
        // avoids re-fetching the same NFT's metadata once per rule.
        // Paced with a small delay to stay under OpenSea's rate limit even
        // when a sweep finds many new listings at once (e.g. right after
        // restart, when nothing is in seenListingHashes yet).
        await sleep(250);
        const { ok, traits } = await fetchNftTraits(listing);
        if (!ok) continue; // couldn't confirm real traits — never buy on unverified data

        for (const rule of activeRules) {
          if (ruleMatchesTraits(rule, traits)) {
            await evaluateAndMaybeBuy(rule, listing, orderHash, tokenId, priceEth, undefined, traits);
            break; // one listing can only be bought once, against the first matching rule
          }
        }
      }

      cursor = data?.next || null;
    } while (cursor && pagesFetched < MAX_PAGES);
  } catch (err) {
    logEvent({ type: 'error', message: `Listings poll failed: ${err.message}` });
  }

  if (seenListingHashes.size > 20000) seenListingHashes.clear();
  listingsPollInFlight = false;
}

async function evaluateAndMaybeBuy(rule, listing, orderHash, tokenId, priceEth, protocolAddress, traits) {
  const verdict = priceIsAcceptable(rule, priceEth);
  const ruleLabel = Array.isArray(rule.criteria) && rule.criteria.length
    ? rule.criteria.map((c) => `${c.trait_type}=${c.value}`).join(' & ')
    : `${rule.trait_type}=${rule.value}`;

  if (!verdict.ok) {
    logEvent({
      type: 'skipped',
      tokenId,
      priceEth,
      rule: rule.id,
      message: `Token #${tokenId}: трейт ${ruleLabel} підтверджено, ${priceEth} ETH — ${verdict.reason}. Не купую.`,
    });
    return;
  }

  logEvent({
    type: 'seen',
    tokenId,
    priceEth,
    rule: rule.id,
    message: `Token #${tokenId}: трейт ${ruleLabel} підтверджено, ${priceEth} ETH — ціна ОК, купую негайно.`,
  });
  await attemptBuy(rule, orderHash, tokenId, priceEth, protocolAddress ?? listing.protocol_address, traits);
}

// Disabled by request: the periodic full-sweep safety net (pollListings)
// mostly surfaced listings the Stream path had already missed, which by
// then were usually already bought by someone else anyway — not worth the
// log noise or API calls. Stream (onItemListed above) is now the only
// detection path. The pollListings function is left defined in case it's
// ever needed again (e.g. call it manually or re-enable the interval below).
// setInterval(pollListings, 60_000);

streamClient.onTraitOffer(COLLECTION_SLUG, async (event) => {
  const payload = event.payload;
  if (!global.__loggedTraitOfferOnce) {
    global.__loggedTraitOfferOnce = true;
    console.log('[trait_offer raw payload]', JSON.stringify(payload));
  }

  const makerAddress = (payload.maker?.address || '').toLowerCase();
  const isOwnOffer = makerAddress === wallet.address.toLowerCase();

  // Multi-trait offers (e.g. Era=X AND Faction=Y combined) put trait_criteria
  // to null and list the individual criteria in trait_criteria_list instead —
  // check both shapes.
  const criteriaList = payload.trait_criteria
    ? [payload.trait_criteria]
    : (payload.trait_criteria_list || []);

  const matchingCriterion = criteriaList.find((c) => {
    const type = c.type || c.trait_type;
    const value = c.value || c.trait_name;
    return type && value;
  });

  if (!matchingCriterion) {
    console.log('[trait_offer EXTRACTION FAILED] raw payload:', JSON.stringify(payload));
    return;
  }

  const priceEth = Number(
    ethers.formatUnits(payload.base_price, payload.payment_token?.decimals ?? 18)
  );

  // Polling (pollTraitOffers) is the confirmed-reliable source for the dashboard
  // sidebar and highestSeenBidEth — this stream handler is just a bonus fast-path
  // for triggering a rebid slightly sooner if this event type does fire.
  if (isOwnOffer) return; // don't react to our own offer echoed back

  // An offer can carry several trait criteria at once — check ALL of them
  // against our rules, not just the first one found.
  for (const criterion of criteriaList) {
    const cType = criterion.type || criterion.trait_type;
    const cValue = criterion.value || criterion.trait_name;
    if (!cType || !cValue) continue;

    const rule = config.autoOffers.find(
      (r) =>
        r.enabled &&
        r.status !== 'at_ceiling' &&
        r.trait_type.toLowerCase() === cType.toLowerCase() &&
        r.value.toLowerCase() === String(cValue).toLowerCase()
    );
    if (!rule) continue;

    if (rule.currentPriceEth != null && priceEth <= rule.currentPriceEth) continue;

    await handlePotentialOutbid(rule, priceEth, 'stream');
  }
});

// ---------- sale detection + profit tracking for relisted NFTs ----------
streamClient.onItemSold(COLLECTION_SLUG, async (event) => {
  try {
    const payload = event.payload;

    if (!global.__loggedItemSoldOnce) {
      global.__loggedItemSoldOnce = true;
      console.log('[item_sold RAW PAYLOAD]', JSON.stringify(payload, null, 2));
    }

    const nftIdParts = payload.item?.nft_id?.split('/') || [];
    const tokenId = nftIdParts[2];
    if (!tokenId) {
      console.log('[item_sold] could not parse tokenId from nft_id:', payload.item?.nft_id);
      return;
    }

    // Only care about sales of NFTs WE listed via auto-relist — match by
    // tokenId AND require the seller (maker) to be our own wallet, not just
    // tokenId alone. tokenId-only matching is a real bug we hit: a stale or
    // leftover autoRelistings entry for a token can coincide with a totally
    // unrelated sale between two other people, wrongly recording it as our
    // trade. Same maker-field convention used for offers elsewhere in this
    // file (extractOfferMaker).
    const sellerAddress = (
      payload.maker?.address ||
      payload.protocol_data?.parameters?.offerer ||
      ''
    ).toLowerCase();
    if (sellerAddress !== wallet.address.toLowerCase()) return; // not our sale

    const candidates = config.autoRelistings.filter(
      (e) => e.tokenId === String(tokenId) && e.status !== 'sold'
    );
    if (!candidates.length) return; // not one of ours (or already recorded)
    const entry =
      candidates.find((e) => e.status === 'active') ||
      candidates.sort((a, b) => (b.expirationTime ?? 0) - (a.expirationTime ?? 0))[0];

    const rawSalePrice = payload.sale_price;
    const decimals = payload.payment_token?.decimals ?? 18;
    if (rawSalePrice == null) {
      console.log('[item_sold] no sale_price in payload — cannot record profit for token', tokenId);
      return;
    }
    const soldPriceEth = Number(ethers.formatUnits(rawSalePrice, decimals));

    // Fees (OpenSea platform fee + this collection's creator royalty) come
    // out of the seller's proceeds automatically on-chain — we never see
    // that portion of the ETH, so subtract it here for an accurate net
    // profit figure rather than reporting the gross sale price.
    const netProceedsEth = soldPriceEth * (1 - RELIST_FEES_PCT / 100);
    const profitEth = entry.purchasePriceEth != null ? netProceedsEth - entry.purchasePriceEth : null;

    entry.status = 'sold';
    entry.soldPriceEth = soldPriceEth;
    entry.netProceedsEth = Math.round(netProceedsEth * 1e6) / 1e6;
    entry.profitEth = profitEth != null ? Math.round(profitEth * 1e6) / 1e6 : null;
    entry.soldAt = new Date().toISOString();
    await saveConfig();

    logEvent({
      type: 'sold',
      tokenId,
      priceEth: soldPriceEth,
      message:
        entry.profitEth != null
          ? `Token #${tokenId}: ПРОДАНО за ${soldPriceEth} ETH — профіт ${entry.profitEth} ETH (купівля ${entry.purchasePriceEth} ETH, після комісій)`
          : `Token #${tokenId}: ПРОДАНО за ${soldPriceEth} ETH (ціна купівлі невідома — профіт не порахувати)`,
    });
  } catch (err) {
    console.error('[item_sold ERROR]', err);
  }
});

// ---------- dashboard API ----------
const app = express();
app.use(express.json());
app.use(express.static('public'));

app.post('/api/test-listing', async (req, res) => {
  const { tokenId } = req.body;
  if (!tokenId) return res.status(400).json({ ok: false, error: 'tokenId is required' });

  try {
    const url = `https://api.opensea.io/api/v2/listings/collection/${COLLECTION_SLUG}/nfts/${tokenId}/best`;
    const r = await fetch(url, { headers: { 'x-api-key': OPENSEA_API_KEY } });

    if (r.status === 404) {
      return res.json({ ok: false, error: `Token #${tokenId} наразі не має активного лістингу на OpenSea.` });
    }
    if (!r.ok) {
      const bodyText = await r.text().catch(() => '');
      return res.json({ ok: false, error: `HTTP ${r.status}: ${bodyText.slice(0, 200)}` });
    }

    const listing = await r.json();
    const rawAmount = listing.price?.current?.value;
    const decimals = listing.price?.current?.decimals ?? 18;
    if (rawAmount == null) {
      return res.json({ ok: false, error: 'Не вдалось прочитати ціну з відповіді API.' });
    }
    const priceEth = Number(ethers.formatUnits(rawAmount, decimals));
    const orderHash = listing.order_hash;
    const contract = listing.asset?.contract;
    if (!contract) {
      return res.json({ ok: false, error: 'Відповідь API не містить адреси контракту для цього токена.' });
    }

    const pseudoListing = { asset: { contract, identifier: String(tokenId) }, order_hash: orderHash };
    const { ok, traits } = await fetchNftTraits(pseudoListing);
    if (!ok) {
      return res.json({ ok: false, error: 'Не вдалось отримати реальні трейти токена.' });
    }

    const activeRules = config.rules.filter((r) => r.enabled);
    let matchedRule = null;
    for (const rule of activeRules) {
      if (ruleMatchesTraits(rule, traits)) {
        matchedRule = rule;
        break;
      }
    }

    logEvent({
      type: 'config',
      message: `Ручний тест: token #${tokenId}, ${priceEth} ETH, трейти: ${traits.map((t) => `${t.trait_type}=${t.value}`).join(', ')}`,
    });

    if (!matchedRule) {
      return res.json({ ok: true, matched: false, priceEth, traits });
    }

    await evaluateAndMaybeBuy(matchedRule, pseudoListing, orderHash, tokenId, priceEth, listing.protocol_address, traits);
    res.json({ ok: true, matched: true, rule: matchedRule.id, priceEth, traits });
  } catch (err) {
    res.status(500).json({ ok: false, error: err.message });
  }
});

// Remove a bogus/garbage entry from the profit ledger — e.g. one incorrectly
// recorded due to the tokenId-only matching bug (fixed above, but this
// cleans up entries already written before the fix). Matches by tokenId; if
// several entries share that tokenId, pass soldAt to disambiguate.
app.post('/api/remove-relisting-entry', async (req, res) => {
  const { tokenId, soldAt } = req.body;
  if (!tokenId) return res.status(400).json({ ok: false, error: 'tokenId is required' });
  const before = config.autoRelistings.length;
  config.autoRelistings = config.autoRelistings.filter((e) => {
    if (e.tokenId !== String(tokenId)) return true;
    if (soldAt && e.soldAt !== soldAt) return true;
    return false;
  });
  const removed = before - config.autoRelistings.length;
  await saveConfig();
  logEvent({ type: 'config', message: `Видалено ${removed} запис(и) для token #${tokenId} з профіт-ліджера` });
  res.json({ ok: true, removed });
});

app.post('/api/manual-sale', async (req, res) => {
  // One-off backfill for a real trade the bot didn't catch itself — e.g. a
  // sale that happened before onItemSold was wired up. Not meant for normal
  // operation; reuses the exact same autoRelistings/profit bookkeeping as a
  // real detected sale so it shows up in the Profit tab identically.
  const { tokenId, purchasePriceEth, soldPriceEth, criteria, soldAt } = req.body;
  if (!tokenId || purchasePriceEth == null || soldPriceEth == null) {
    return res.status(400).json({ ok: false, error: 'tokenId, purchasePriceEth, and soldPriceEth are required' });
  }
  const netProceedsEth = Math.round(soldPriceEth * (1 - RELIST_FEES_PCT / 100) * 1e6) / 1e6;
  const profitEth = Math.round((netProceedsEth - purchasePriceEth) * 1e6) / 1e6;
  const entry = {
    id: `relist_${tokenId}_manual_${Date.now()}`,
    tokenId: String(tokenId),
    criteria: Array.isArray(criteria) ? criteria : [],
    purchasePriceEth,
    soldPriceEth,
    netProceedsEth,
    profitEth,
    soldAt: soldAt || new Date().toISOString(),
    status: 'sold',
  };
  config.autoRelistings.push(entry);
  await saveConfig();
  logEvent({
    type: 'sold',
    tokenId,
    priceEth: soldPriceEth,
    message: `Token #${tokenId}: ПРОДАНО за ${soldPriceEth} ETH (додано вручну) — профіт ${profitEth} ETH`,
  });
  res.json({ ok: true, entry });
});

app.post('/api/test-relist', async (req, res) => {
  // Manually trigger the auto-relist flow for a token you already own —
  // reuses the exact same computeTraitFloor + placeRelisting logic that
  // runs automatically after a real snipe, so this is a genuine end-to-end
  // test of createListing (which costs nothing — off-chain, cancellable).
  const { tokenId, purchasePriceEth } = req.body;
  if (!tokenId) return res.status(400).json({ ok: false, error: 'tokenId is required' });

  try {
    const collResp = await fetch(
      `https://api.opensea.io/api/v2/collections/${COLLECTION_SLUG}`,
      { headers: { 'x-api-key': OPENSEA_API_KEY } }
    );
    if (!collResp.ok) {
      return res.json({ ok: false, error: `Could not fetch collection info (HTTP ${collResp.status})` });
    }
    const collData = await collResp.json();
    const contract = collData?.contracts?.[0]?.address;
    if (!contract) {
      return res.json({ ok: false, error: 'Collection contract address not found in API response' });
    }

    const pseudoListing = { asset: { contract, identifier: String(tokenId) }, order_hash: 'manual-relist-test' };
    const { ok, traits } = await fetchNftTraits(pseudoListing);
    if (!ok) {
      return res.json({ ok: false, error: `Could not fetch traits for token #${tokenId}` });
    }

    const factionTrait = traits.find((t) => t.trait_type === 'Faction');
    if (!factionTrait) {
      return res.json({ ok: false, error: `Token #${tokenId} has no Faction trait`, traits });
    }

    logEvent({
      type: 'config',
      message: `Ручний тест релістингу: token #${tokenId}, трейти: ${traits.map((t) => `${t.trait_type}=${t.value}`).join(', ')}`,
    });

    const pseudoRule = { trait_type: 'Faction', value: factionTrait.value };
    await startAutoRelist(pseudoRule, tokenId, contract, traits, purchasePriceEth ?? null);
    res.json({ ok: true, traits });
  } catch (err) {
    res.status(500).json({ ok: false, error: err.message });
  }
});

app.post('/api/test-trait-floor', async (req, res) => {
  // Accepts either the old single-trait shape ({trait_type, value}) or the
  // new multi-criteria shape ({criteria: [{trait_type, value}, ...]}) — e.g.
  // Era + Faction together, since different Era/Faction combinations floor
  // very differently within the same collection.
  let criteria = req.body.criteria;
  if (!criteria && req.body.trait_type && req.body.value) {
    criteria = [{ trait_type: req.body.trait_type, value: req.body.value }];
  }
  if (!Array.isArray(criteria) || criteria.length === 0) {
    return res.status(400).json({ ok: false, error: 'Provide either {trait_type, value} or {criteria: [{trait_type, value}, ...]}' });
  }
  const label = criteria.map((c) => `${c.trait_type}=${c.value}`).join(' & ');
  try {
    logEvent({ type: 'config', message: `Ручний тест: рахую флор (${label})...` });
    const floorEth = await computeTraitFloor(criteria);
    if (floorEth == null) {
      logEvent({ type: 'config', message: `Ручний тест: не знайдено активних лістингів (${label})` });
      return res.json({ ok: true, found: false });
    }
    logEvent({ type: 'config', message: `Ручний тест: флор (${label}) = ${floorEth} ETH` });
    res.json({ ok: true, found: true, floorEth });
  } catch (err) {
    res.status(500).json({ ok: false, error: err.message });
  }
});

app.get('/api/traits', (req, res) => {
  res.json(cachedTraits);
});

// On-demand fast (4x concurrent) re-sweep, optionally scoped to just one
// section — e.g. so a stuck/slow rare rule in one section doesn't make the
// person wait behind the other section's queue. Fires and returns
// immediately; poll /api/state.ruleFloors for results as they land.
app.post('/api/refresh-rule-floors', async (req, res) => {
  const only = req.body?.only === 'midtier' || req.body?.only === 'snipe' ? (req.body.only === 'midtier' ? 'midtier' : 'snipe') : null;
  if (refreshingRuleFloors) {
    return res.json({ ok: true, alreadyRunning: true });
  }
  refreshRuleFloors(true, only).catch((err) => console.error('[refresh-rule-floors]', err));
  res.json({ ok: true, started: true });
});

// OpenSea's /api/v2/traits endpoint only gives MARGINAL counts per trait_type
// (how many are Era=Future, separately how many are Faction=Temple — never
// the joint "how many are BOTH"). There's no live endpoint for that. But we
// have it anyway: these are EXACT box sizes from the full reveal-odds tables
// the user provided 2026-09-11, cross-checked and confirmed against OpenSea's
// real Era/Faction marginals (every row here sums correctly against both).
// Static — a collection's Era×Faction box sizes don't change after mint.
// Far Future / Forgotten aren't in the source tables (mega-rare bonus Eras,
// ~100 NFT each) — not covered here, shown as unknown if hit.
const ERA_FACTION_COUNTS = {
  'Prehistoric|Non Aligned': 2200, 'Prehistoric|Temple of the Blok': 145, 'Prehistoric|Order of the Cog': 105,
  'Medieval|Non Aligned': 1745, 'Medieval|Temple of the Blok': 365, 'Medieval|Order of the Cog': 340,
  'Modern|Non Aligned': 1735, 'Modern|Temple of the Blok': 345, 'Modern|Order of the Cog': 370,
  'Future|Non Aligned': 1905, 'Future|Temple of the Blok': 290, 'Future|Order of the Cog': 255,
};

// Read-only rarity lookup: given a token ID, fetch its REAL traits (same
// verified path attemptBuy uses — never trust cached/stale data) and, for
// each trait, how many collection-wide NFTs share that value (from the
// traits endpoint's own counts, refreshed every 10 min). No buy logic
// touched at all — safe to call on any token, listed or not, with dryRun on
// or off.
app.get('/api/token-rarity/:tokenId', async (req, res) => {
  const { tokenId } = req.params;
  if (!tokenId) return res.status(400).json({ ok: false, error: 'tokenId is required' });
  try {
    if (!collectionContract) {
      const collResp = await fetch(
        `https://api.opensea.io/api/v2/collections/${COLLECTION_SLUG}`,
        { headers: { 'x-api-key': OPENSEA_API_KEY } }
      );
      if (!collResp.ok) return res.json({ ok: false, error: `Не вдалось визначити адресу контракту (HTTP ${collResp.status})` });
      const collData = await collResp.json();
      collectionContract = collData?.contracts?.[0]?.address || null;
    }
    if (!collectionContract) {
      return res.json({ ok: false, error: 'Адреса контракту колекції невідома' });
    }

    const pseudoListing = { asset: { contract: collectionContract, identifier: String(tokenId) } };
    const { ok, traits } = await fetchNftTraits(pseudoListing);
    if (!ok || !traits.length) {
      return res.json({ ok: false, error: `Токен #${tokenId} не знайдено або нема трейтів (перевір номер)` });
    }

    const collectionTotal = Object.values(cachedTraits.counts?.Faction || {}).reduce((a, b) => a + b, 0) || null;
    const pct = (count) => (count != null && collectionTotal ? Math.round((count / collectionTotal) * 10000) / 100 : null);
    const enriched = traits.map((t) => {
      const count = cachedTraits.counts?.[t.trait_type]?.[t.value];
      return { trait_type: t.trait_type, value: t.value, count: count ?? null, pctOfCollection: pct(count) };
    });

    // Bonus row: the Era+Faction JOINT count, which no single OpenSea field
    // gives you (see ERA_FACTION_COUNTS above).
    const eraVal = traits.find((t) => t.trait_type === 'Era')?.value;
    const factionVal = traits.find((t) => t.trait_type === 'Faction')?.value;
    if (eraVal && factionVal) {
      const comboCount = ERA_FACTION_COUNTS[`${eraVal}|${factionVal}`] ?? null;
      enriched.push({
        trait_type: 'Era + Faction',
        value: `${eraVal} + ${factionVal}`,
        count: comboCount,
        pctOfCollection: pct(comboCount),
      });
    }

    res.json({ ok: true, tokenId, traits: enriched, collectionTotal });
  } catch (err) {
    res.status(500).json({ ok: false, error: err.message });
  }
});

app.get('/api/trait-offers', async (req, res) => {
  const { trait_type, value } = req.query;
  if (!trait_type || !value) {
    return res.status(400).json({ ok: false, error: 'trait_type and value are required' });
  }
  try {
    const url = `https://api.opensea.io/api/v2/offers/collection/${COLLECTION_SLUG}/traits?type=${encodeURIComponent(trait_type)}&value=${encodeURIComponent(value)}`;
    const r = await fetch(url, { headers: { 'x-api-key': OPENSEA_API_KEY } });
    const data = await r.json();
    const offers = data?.offers || [];
    const top = offers[0];
    let bestOfferEth = null;
    if (top) {
      const rawAmount = top.price?.value ?? top.protocol_data?.parameters?.offer?.[0]?.startAmount;
      const decimals = top.price?.decimals ?? 18;
      if (rawAmount != null) {
        bestOfferEth = Number(ethers.formatUnits(rawAmount, decimals));
      } else {
        console.log('[trait-offers] could not find price in top offer, raw:', JSON.stringify(top));
      }
    }
    res.json({ ok: true, bestOfferEth, count: offers.length });
  } catch (err) {
    res.status(500).json({ ok: false, error: err.message });
  }
});

app.get('/api/state', (req, res) => {
  const liveTopOffersByRule = config.autoOffers.map((r) => ({
    ruleId: r.id,
    trait_type: r.trait_type,
    value: r.value,
    offers: liveTopOffers[r.id] || [],
  }));
  const soldEntries = config.autoRelistings.filter((e) => e.status === 'sold');
  const profit = {
    soldCount: soldEntries.length,
    totalCostEth: Math.round(soldEntries.reduce((sum, e) => sum + (e.purchasePriceEth ?? 0), 0) * 1e6) / 1e6,
    totalRevenueEth: Math.round(soldEntries.reduce((sum, e) => sum + (e.netProceedsEth ?? 0), 0) * 1e6) / 1e6,
    totalProfitEth: Math.round(soldEntries.reduce((sum, e) => sum + (e.profitEth ?? 0), 0) * 1e6) / 1e6,
    items: soldEntries,
  };
  res.json({
    config,
    floor: { eth: currentFloorEth, lastCheck: lastFloorCheck },
    balances: cachedBalances,
    collection: COLLECTION_SLUG,
    wallet: wallet.address,
    activity: activityLog.slice(0, 50),
    liveTopOffers: liveTopOffersByRule,
    profit,
    ruleFloors: ruleFloorCache,
  });
});

// Read-only status JSON for a local dashboard card. Built purely from memory —
// no marketplace/RPC calls per request. Never forward activity message texts:
// RPC errors can embed the RPC URL together with its API key.
app.get('/healthz', (req, res) => {
  res.status(200).json({ ok: true });
});

app.get('/api/summary', (req, res) => {
  const now = Date.now();
  const olderThan = (iso, ms) => !iso || now - new Date(iso).getTime() > ms;
  const eth = (n, digits = 3) => `${Number(n).toFixed(digits)} ETH`;

  const entries = config.autoRelistings;
  const sold = entries.filter((e) => e.status === 'sold');
  const open = entries.filter((e) => !['sold', 'superseded', 'disabled'].includes(e.status));
  const sum = (field) => sold.reduce((acc, e) => acc + (e[field] ?? 0), 0);
  const pnl = Math.round(sum('profitEth') * 1e6) / 1e6;
  const trend = pnl > 0 ? 'up' : pnl < 0 ? 'down' : 'flat';
  const pnlDigits = pnl !== 0 && Math.abs(pnl) < 0.001 ? 6 : 3;
  const pnlText = pnl === 0 ? '0 ETH' : `${pnl > 0 ? '+' : '-'}${eth(Math.abs(pnl), pnlDigits)}`;

  const rulesOn = config.rules.filter((r) => r.enabled).length;
  const rpcStale = olderThan(cachedBalances.lastCheck, 5 * 60_000);
  const status = !config.enabled ? 'idle' : rpcStale ? 'error' : 'running';
  const mode = !config.enabled
    ? 'Снайпінг вимкнено'
    : `Снайпінг увімкнено${config.dryRun ? ' (dry run)' : ''}: правил ${rulesOn}`;
  const headline = currentFloorEth != null ? `${mode} · флор ${eth(currentFloorEth, 4)}` : mode;

  const alerts = [];
  if (rpcStale) {
    alerts.push({ level: config.enabled ? 'error' : 'warn', text: 'Баланс гаманця не оновлюється понад 5 хв (RPC)' });
  }
  const recentErrors = activityLog.filter((a) => a.type === 'error' && !olderThan(a.time, 60 * 60_000)).length;
  if (recentErrors > 0) alerts.push({ level: 'warn', text: `Помилок за останню годину: ${recentErrors}` });
  if (config.enabled && config.dryRun) alerts.push({ level: 'info', text: 'Dry run: покупки не відправляються' });

  const metrics = [
    { label: 'Продано', value: String(sold.length) },
    { label: 'Відкрито', value: String(open.length) },
    { label: 'Куплено на', value: eth(sum('purchasePriceEth')) },
    { label: 'Виручка нетто', value: eth(sum('netProceedsEth')) },
    { label: 'Правил увімкнено', value: `${rulesOn} / ${config.rules.length}` },
  ];
  if (currentFloorEth != null) metrics.push({ label: 'Флор', value: eth(currentFloorEth, 4) });
  if (cachedBalances.eth != null) metrics.push({ label: 'Баланс', value: eth(cachedBalances.eth, 4) });

  res.json({
    status,
    headline,
    highlight: { label: 'PnL', value: pnlText, note: 'весь час, без газу', trend },
    metrics,
    alerts,
    updated_at: new Date(now).toISOString(),
  });
});

app.post('/api/config', async (req, res) => {
  const incoming = req.body;
  if (typeof incoming.enabled === 'boolean') config.enabled = incoming.enabled;
  if (typeof incoming.dryRun === 'boolean') config.dryRun = incoming.dryRun;
  if (Array.isArray(incoming.rules)) {
    // An archetype rule ships with a PLACEHOLDER maxPriceEth (0.5) and
    // priceConfirmed:false. The bulk reveal-toggle refuses to enable a rule
    // that's still on the placeholder. Editing its maxPriceEth from the
    // dashboard is what confirms the price — detect that here by diffing
    // against the previous value, and carry an already-confirmed flag forward.
    const prevById = new Map(config.rules.map((r) => [r.id, r]));
    for (const r of incoming.rules) {
      if (!r.archetypeSnipe) continue;
      const prev = prevById.get(r.id);
      if (!prev) continue;
      if (prev.priceConfirmed) r.priceConfirmed = true;
      if (Number(prev.maxPriceEth) !== Number(r.maxPriceEth)) r.priceConfirmed = true;
    }
    config.rules = incoming.rules;
  }
  if (typeof incoming.archetypeHoldMode === 'boolean') config.archetypeHoldMode = incoming.archetypeHoldMode;
  if (typeof incoming.autoRelistEnabled === 'boolean' && incoming.autoRelistEnabled !== config.autoRelistEnabled) {
    config.autoRelistEnabled = incoming.autoRelistEnabled;
    if (!config.autoRelistEnabled) {
      // Decisive off-switch: immediately pull every currently active relisting
      // from the market, not just stop creating/renewing new ones. Point of
      // this toggle is to disappear fast once someone starts price-fighting
      // the bot specifically.
      const activeEntries = config.autoRelistings.filter((e) => e.status === 'active');
      for (const entry of activeEntries) {
        await cancelRelistingOrder(entry);
        entry.status = 'disabled';
      }
      if (activeEntries.length) {
        logEvent({ type: 'config', message: `Авто-релістинг вимкнено — знято ${activeEntries.length} активних лістингів з продажу` });
      }
    }
  }
  await saveConfig();
  logEvent({ type: 'config', message: 'Config updated from dashboard' });
  res.json({ ok: true, config });
});

app.post('/api/rules', async (req, res) => {
  const rule = req.body;
  if (!rule.id) rule.id = rule.trait_type.toLowerCase().replace(/\s+/g, '-') + '-' + rule.value.toLowerCase().replace(/\s+/g, '-');
  config.rules.push(rule);
  await saveConfig();
  logEvent({ type: 'config', message: `Rule added: ${rule.trait_type}=${rule.value}` });
  res.json({ ok: true, config });
});

// One-off prep for the collection reveal: seed 12 disabled snipe rules
// targeting the rarest non-1-of-1 Archetype per Era×Faction combo (chosen
// from the reveal-odds tables shared before reveal — see chat history for
// the rarity analysis). Idempotent: skips any rule whose trait_type+value
// already exists, so it's safe to call more than once (e.g. after tweaking
// this list). All start disabled and with a PLACEHOLDER maxPriceEth — the
// real Era+Faction floor at reveal time is unknown in advance, so these
// need a manual price sanity-check before flipping them on, not a blind trust.
// The rarest non-1-of-1 Archetype per Era x Faction. `era` is confirmed (seen
// daily in live data); the Archetype `value` names are our best guess from the
// pre-reveal rarity tables and MUST be sanity-checked against real data the
// moment the reveal lands. Each rule pins Era + Faction + Archetype together
// (rule.criteria) so a non-unique archetype name can't fire on the wrong Era.
// `rarity1in` = "1 in X" and `exactCount` = the literal headcount, both taken
// directly from the full pre-reveal reveal-odds tables (2026-09-11, all 4
// core-Era boxes) — not derived/estimated, the user provided the source
// tables with per-archetype Count and Box-odds columns. Verified: summing
// every archetype's Count within each Era+Faction "box" reproduces that box's
// own listed size exactly (e.g. Prehistoric Non Aligned sums to 2200, matching
// its "1 of 1: 1 in 2,200" row) — the source data is internally consistent.
// Each of these 12 is confirmed to be the rarest NON-1-of-1 archetype in its
// Era×Faction box (the 1-of-1 in each box is rarer still, one per box, 12
// total across the collection — deliberately not auto-sniped here, its price
// is unpredictable and needs a human call, not a floor-relative rule).
const ARCHETYPE_SEED = [
  // Non Aligned — ultra-rare tier (1 in 347-440 within its own huge Faction basket)
  { era: 'Prehistoric', faction: 'Non Aligned', value: 'Village Elder', floorTolerancePct: 15, rarity1in: 440, exactCount: 5 },
  { era: 'Medieval', faction: 'Non Aligned', value: 'King', floorTolerancePct: 15, rarity1in: 349, exactCount: 5 },
  { era: 'Modern', faction: 'Non Aligned', value: 'The Icons', floorTolerancePct: 15, rarity1in: 347, exactCount: 5 },
  { era: 'Future', faction: 'Non Aligned', value: 'The Titans', floorTolerancePct: 15, rarity1in: 381, exactCount: 5 },
  // Order of the Cog — mid-rare tier (1 in 10-25)
  { era: 'Prehistoric', faction: 'Order of the Cog', value: 'Master Tinkerer', floorTolerancePct: 8, rarity1in: 21, exactCount: 5 },
  { era: 'Medieval', faction: 'Order of the Cog', value: 'Alchemist Grandmaster', floorTolerancePct: 8, rarity1in: 11, exactCount: 30 },
  { era: 'Modern', faction: 'Order of the Cog', value: 'The Master', floorTolerancePct: 8, rarity1in: 25, exactCount: 15 },
  { era: 'Future', faction: 'Order of the Cog', value: 'The Defector', floorTolerancePct: 8, rarity1in: 10, exactCount: 25 },
  // Temple of the Blok — mid-rare tier (1 in 19-29)
  { era: 'Prehistoric', faction: 'Temple of the Blok', value: 'Chief Shaman', floorTolerancePct: 8, rarity1in: 29, exactCount: 5 },
  { era: 'Medieval', faction: 'Temple of the Blok', value: 'Archmage', floorTolerancePct: 8, rarity1in: 24, exactCount: 15 },
  { era: 'Modern', faction: 'Temple of the Blok', value: 'All Star', floorTolerancePct: 8, rarity1in: 23, exactCount: 15 },
  { era: 'Future', faction: 'Temple of the Blok', value: 'The Hand', floorTolerancePct: 8, rarity1in: 19, exactCount: 15 },
];
const ARCHETYPE_PLACEHOLDER_PRICE = 0.5;

function buildArchetypeRule(seed) {
  return {
    id: 'archetype-' + seed.value.toLowerCase().replace(/\s+/g, '-'),
    trait_type: 'Archetype',
    value: seed.value,
    rarity1in: seed.rarity1in,
    exactCount: seed.exactCount,
    criteria: [
      { trait_type: 'Era', value: seed.era },
      { trait_type: 'Faction', value: seed.faction },
      { trait_type: 'Archetype', value: seed.value },
    ],
    floorTolerancePct: seed.floorTolerancePct, // unused for archetype gate (maxPriceEth only), kept for the UI
    maxPriceEth: ARCHETYPE_PLACEHOLDER_PRICE,
    enabled: false,
    archetypeSnipe: true, // tag for bulk enable/disable on the dashboard
    priceConfirmed: false, // must set a real maxPriceEth before the bulk toggle will enable it
  };
}

app.post('/api/seed-archetype-rules', async (req, res) => {
  const byId = new Map(config.rules.map((r) => [r.id, r]));
  const added = [];
  const upgraded = [];
  for (const seed of ARCHETYPE_SEED) {
    const fresh = buildArchetypeRule(seed);
    const existing = byId.get(fresh.id);
    if (!existing) {
      config.rules.push(fresh);
      added.push(fresh.id);
      continue;
    }
    // Upgrade an older seeded rule in place: add Era+Faction criteria and the
    // priceConfirmed flag if missing, WITHOUT touching a maxPriceEth the
    // person may have already tuned or its enabled state.
    let changed = false;
    if (!Array.isArray(existing.criteria) || existing.criteria.length < 3) {
      existing.criteria = fresh.criteria;
      changed = true;
    }
    if (typeof existing.priceConfirmed !== 'boolean') {
      existing.priceConfirmed = Number(existing.maxPriceEth) !== ARCHETYPE_PLACEHOLDER_PRICE;
      changed = true;
    }
    if (!existing.trait_type) { existing.trait_type = 'Archetype'; changed = true; }
    if (existing.rarity1in == null) { existing.rarity1in = fresh.rarity1in; changed = true; }
    if (existing.exactCount == null) { existing.exactCount = fresh.exactCount; changed = true; }
    if (changed) upgraded.push(existing.id);
  }
  await saveConfig();
  logEvent({
    type: 'config',
    message: `Archetype-правила: додано ${added.length}, оновлено ${upgraded.length}. Встанови реальний maxPriceEth по кожному — з заглушкою ${ARCHETYPE_PLACEHOLDER_PRICE} ETH bulk-перемикач НЕ увімкне правило.`,
  });
  res.json({ ok: true, added, upgraded, config });
});

// ---------- mid-tier archetype rules (reveal, flip not hold) ----------
// The 12 archetypeSnipe rules above are the rarest non-1-of-1 per box, priced
// on maxPriceEth alone (no market floor exists for something that rare) and
// held rather than flipped. These 8 are one tier down (10-25 copies) — common
// enough that a real per-archetype floor should form quickly after the
// reveal, so unlike archetypeSnipe rules they use the SAME price gate as the
// regular Faction rules (collection floor + floorTolerancePct + maxPriceEth,
// see priceIsAcceptable) and flip automatically like a normal snipe (no
// archetypeSnipe flag, so attemptBuy's hold branch never triggers for these).
// All 8 are Non Aligned: Order of the Cog / Temple of the Blok already have a
// standing Faction-wide snipe rule that buys ANY archetype in them near floor,
// so an archetype-specific mid-tier rule there would just be redundant with
// it. Non Aligned has no such standing rule (77% of the collection, correctly
// left alone per 2026-09-11 discussion — floor there is thin), so this is
// the only way to reach these Non Aligned archetypes at all.
// floorTolerancePct/maxPriceEth start as reasonable placeholders — the person
// tunes both by hand from the dashboard before enabling each one; no
// priceConfirmed lock here (unlike archetypeSnipe) since the floor gate
// itself is already a real safety bound, not a blind ceiling.
const ARCHETYPE_MIDTIER_SEED = [
  { era: 'Prehistoric', faction: 'Non Aligned', value: 'Leaders', exactCount: 10 },
  { era: 'Medieval', faction: 'Non Aligned', value: 'Heirs', exactCount: 10 },
  { era: 'Prehistoric', faction: 'Non Aligned', value: 'Commanders', exactCount: 25 },
  { era: 'Prehistoric', faction: 'Non Aligned', value: 'Melee Captain', exactCount: 25 },
  { era: 'Prehistoric', faction: 'Non Aligned', value: 'Ranged Captain', exactCount: 25 },
  { era: 'Medieval', faction: 'Non Aligned', value: 'Wraith', exactCount: 20 },
  { era: 'Modern', faction: 'Non Aligned', value: 'The Senate', exactCount: 20 },
  { era: 'Future', faction: 'Non Aligned', value: 'The Board', exactCount: 20 },
  // Expanded 2026-09-12 post-reveal, from LIVE /api/traits Archetype counts
  // (real data, not pre-reveal estimates) — every archetype with count <= 79
  // across the whole collection that isn't already a top-12 archetypeSnipe
  // rule. Same rule shape as the original 8: floor-gated, flips on buy.
  { era: 'Prehistoric', faction: 'Non Aligned', value: 'Tripping Cavemen', exactCount: 50 },
  { era: 'Prehistoric', faction: 'Non Aligned', value: 'Berserker', exactCount: 50 },
  { era: 'Prehistoric', faction: 'Temple of the Blok', value: 'Shaman', exactCount: 40 },
  { era: 'Medieval', faction: 'Non Aligned', value: 'The Court', exactCount: 60 },
  { era: 'Medieval', faction: 'Non Aligned', value: 'Dragon Knight', exactCount: 30 },
  { era: 'Medieval', faction: 'Non Aligned', value: 'Dark Knight', exactCount: 30 },
  { era: 'Medieval', faction: 'Temple of the Blok', value: 'Necromancer', exactCount: 50 },
  { era: 'Modern', faction: 'Non Aligned', value: 'The Cypherpunks', exactCount: 60 },
  { era: 'Modern', faction: 'Non Aligned', value: 'Zombie', exactCount: 50 },
  { era: 'Modern', faction: 'Non Aligned', value: 'The Broken', exactCount: 50 },
  { era: 'Modern', faction: 'Non Aligned', value: 'The Mummy', exactCount: 45 },
  { era: 'Modern', faction: 'Non Aligned', value: 'The Oligarchs', exactCount: 30 },
  { era: 'Modern', faction: 'Temple of the Blok', value: 'Malefecier', exactCount: 30 },
  { era: 'Modern', faction: 'Order of the Cog', value: 'Rogue', exactCount: 30 },
  { era: 'Future', faction: 'Non Aligned', value: 'The Agents', exactCount: 50 },
  { era: 'Future', faction: 'Non Aligned', value: 'The Hollow', exactCount: 50 },
  { era: 'Future', faction: 'Non Aligned', value: 'The Preserved', exactCount: 30 },
  { era: 'Future', faction: 'Temple of the Blok', value: 'The Seer', exactCount: 75 },
  { era: 'Future', faction: 'Temple of the Blok', value: 'The Wayward', exactCount: 25 },
  { era: 'Future', faction: 'Order of the Cog', value: 'The Architects', exactCount: 30 },
  // The two bonus mini-Eras (~100 NFT each, ~1% of collection) — each Faction
  // has exactly ONE archetype value here (no internal rarity tiers, the box is
  // too small), found by live-scanning currently listed tokens 2026-09-12.
  { era: 'Forgotten', faction: 'Non Aligned', value: 'Sleepers', exactCount: 79 },
  { era: 'Far Future', faction: 'Non Aligned', value: 'Tranquil', exactCount: 79 },
  { era: 'Far Future', faction: 'Temple of the Blok', value: 'Ascendents', exactCount: 10 },
  { era: 'Far Future', faction: 'Order of the Cog', value: 'Overlords', exactCount: 10 },
  { era: 'Forgotten', faction: 'Order of the Cog', value: 'Small Gods', exactCount: 10 },
  { era: 'Forgotten', faction: 'Temple of the Blok', value: 'Celestials', exactCount: 10 },
];
const MIDTIER_PLACEHOLDER_PRICE = 0.3;
const MIDTIER_PLACEHOLDER_TOLERANCE = 50; // % over collection floor — a starting guess, meant to be tuned per-rule once a real per-archetype floor is visible

function buildMidTierRule(seed) {
  return {
    id: 'midtier-' + seed.value.toLowerCase().replace(/\s+/g, '-'),
    trait_type: 'Archetype',
    value: seed.value,
    exactCount: seed.exactCount,
    criteria: [
      { trait_type: 'Era', value: seed.era },
      { trait_type: 'Faction', value: seed.faction },
      { trait_type: 'Archetype', value: seed.value },
    ],
    floorTolerancePct: MIDTIER_PLACEHOLDER_TOLERANCE,
    maxPriceEth: MIDTIER_PLACEHOLDER_PRICE,
    enabled: false,
    archetypeMidTier: true, // tag for the dashboard's separate mid-tier section
  };
}

app.post('/api/seed-midtier-archetype-rules', async (req, res) => {
  const byId = new Map(config.rules.map((r) => [r.id, r]));
  const added = [];
  const upgraded = [];
  for (const seed of ARCHETYPE_MIDTIER_SEED) {
    const fresh = buildMidTierRule(seed);
    const existing = byId.get(fresh.id);
    if (!existing) {
      config.rules.push(fresh);
      added.push(fresh.id);
      continue;
    }
    let changed = false;
    if (!Array.isArray(existing.criteria) || existing.criteria.length < 3) {
      existing.criteria = fresh.criteria;
      changed = true;
    }
    if (existing.exactCount == null) { existing.exactCount = fresh.exactCount; changed = true; }
    if (!existing.trait_type) { existing.trait_type = 'Archetype'; changed = true; }
    if (changed) upgraded.push(existing.id);
  }
  await saveConfig();
  logEvent({
    type: 'config',
    message: `Мід-рар правила: додано ${added.length}, оновлено ${upgraded.length}. Виставлені % від флору й maxPrice — заглушки, налаштуй перед увімкненням.`,
  });
  res.json({ ok: true, added, upgraded, config });
});

// Bulk on/off for all archetype-tagged rules at once — this is the "включатель"
// for reveal day, so the person doesn't have to flip 12 individual toggles
// one by one while things are moving fast.
app.post('/api/archetype-rules/toggle', async (req, res) => {
  const { enabled } = req.body;
  if (typeof enabled !== 'boolean') {
    return res.status(400).json({ ok: false, error: 'enabled (boolean) is required' });
  }
  let count = 0;
  const skipped = [];
  for (const rule of config.rules) {
    if (!rule.archetypeSnipe) continue;
    if (enabled && rule.priceConfirmed !== true) {
      // Still on the placeholder price — do NOT enable it. Turning it on would
      // let the bot pay up to the placeholder for that pull.
      rule.enabled = false;
      skipped.push(`${rule.value} (maxPrice ${rule.maxPriceEth} ETH — заглушка)`);
      continue;
    }
    rule.enabled = enabled;
    count++;
  }
  await saveConfig();
  logEvent({
    type: 'config',
    message: skipped.length
      ? `Archetype-правила: ${enabled ? 'УВІМКНЕНО' : 'вимкнено'} ${count} шт. ⚠ ПРОПУЩЕНО ${skipped.length} без підтвердженої ціни: ${skipped.join('; ')}`
      : `Archetype-правила (${count} шт): ${enabled ? 'УВІМКНЕНО' : 'вимкнено'}`,
  });
  res.json({ ok: true, count, skipped, config });
});

app.delete('/api/rules/:id', async (req, res) => {
  config.rules = config.rules.filter((r) => r.id !== req.params.id);
  await saveConfig();
  logEvent({ type: 'config', message: `Rule removed: ${req.params.id}` });
  res.json({ ok: true, config });
});

app.post('/api/auto-offers', async (req, res) => {
  const { trait_type, value, startPriceEth, ceilingEth, minIncrementEth } = req.body;
  if (!trait_type || !value || !startPriceEth || !ceilingEth || !minIncrementEth) {
    return res.status(400).json({ ok: false, error: 'trait_type, value, startPriceEth, ceilingEth, minIncrementEth are required' });
  }
  if (parseFloat(startPriceEth) > parseFloat(ceilingEth)) {
    return res.status(400).json({ ok: false, error: 'startPriceEth cannot be above ceilingEth' });
  }
  const rule = {
    id: `${trait_type.toLowerCase().replace(/\s+/g, '-')}-${value.toLowerCase().replace(/\s+/g, '-')}-${Date.now()}`,
    trait_type,
    value,
    enabled: true,
    startPriceEth: parseFloat(startPriceEth),
    ceilingEth: parseFloat(ceilingEth),
    minIncrementEth: parseFloat(minIncrementEth),
    currentPriceEth: null,
    currentOrderHash: null,
    protocolAddress: null,
    status: 'placing',
  };
  config.autoOffers.push(rule);
  await saveConfig();

  const success = await placeAutoOffer(rule, parseFloat(startPriceEth));
  logEvent({
    type: success ? 'offer_placed' : 'error',
    message: success
      ? `Auto-offer started: ${trait_type}=${value} @ ${startPriceEth} ETH (ceiling ${ceilingEth} ETH)`
      : `Auto-offer failed to start: ${trait_type}=${value}`,
  });
  res.json({ ok: true, config });
});

app.post('/api/auto-offers/:id/retry', async (req, res) => {
  const rule = config.autoOffers.find((r) => r.id === req.params.id);
  if (!rule) return res.status(404).json({ ok: false, error: 'not found' });
  const retryPrice = rule.currentPriceEth ?? rule.startPriceEth ?? rule.ceilingEth;
  rule.status = 'placing';
  rule.lastError = null;
  await saveConfig();
  const success = await placeAutoOffer(rule, retryPrice);
  logEvent({
    type: success ? 'offer_placed' : 'error',
    message: success
      ? `Auto-offer retried successfully: ${rule.trait_type}=${rule.value} @ ${retryPrice} ETH`
      : `Auto-offer retry failed: ${rule.trait_type}=${rule.value}`,
  });
  res.json({ ok: true, config });
});

app.post('/api/auto-offers/:id/toggle', async (req, res) => {
  const rule = config.autoOffers.find((r) => r.id === req.params.id);
  if (!rule) return res.status(404).json({ ok: false, error: 'not found' });
  rule.enabled = !rule.enabled;
  await saveConfig();
  logEvent({ type: 'config', message: `Auto-offer ${rule.enabled ? 'enabled' : 'paused'}: ${rule.trait_type}=${rule.value}` });
  res.json({ ok: true, config });
});

app.delete('/api/auto-offers/:id', async (req, res) => {
  const rule = config.autoOffers.find((r) => r.id === req.params.id);
  if (rule) {
    await cancelAutoOfferOrder(rule);
    config.autoOffers = config.autoOffers.filter((r) => r.id !== req.params.id);
    await saveConfig();
    logEvent({ type: 'config', message: `Auto-offer removed and cancelled: ${rule.trait_type}=${rule.value}` });
  }
  res.json({ ok: true, config });
});

const port = DASHBOARD_PORT || 4173;
app.listen(port, () => {
  console.log(`Dashboard running at http://localhost:${port}`);
});
