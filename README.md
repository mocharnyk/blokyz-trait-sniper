# Blokyz Trait Sniper

Local OpenSea sniper for the [Blokyz](https://opensea.io) collection. One Node process listens to the Stream API, matches new listings against editable trait rules, and can auto-buy, auto-offer, or auto-relist. Rules change in the dashboard without a restart.

This is **not** a hosted service. You run it on your machine with **your** OpenSea key and a dedicated hot wallet. Keep `dryRun: true` until you trust the setup. `PRIVATE_KEY` moves real funds.

## Run

```bash
cp .env.example .env
cp config.example.json config.json
npm install
npm start
```

Open `http://localhost:3847` (or `DASHBOARD_PORT`). Fill `.env` yourself:

| Variable | Meaning |
| --- | --- |
| `PRIVATE_KEY` | Hot wallet only. Never commit it. |
| `RPC_URL` | Ethereum RPC |
| `OPENSEA_API_KEY` | Your OpenSea API key |
| `COLLECTION_SLUG` | Collection slug on OpenSea |
| `DASHBOARD_PORT` | Local dashboard port |

`.env` and `config.json` are gitignored.

## Safety

- Start with `enabled: false` and `dryRun: true` in `config.json`.
- Cap each rule with `maxPriceEth`.
- Do not reuse a vault wallet. Do not paste keys into chat or git.
