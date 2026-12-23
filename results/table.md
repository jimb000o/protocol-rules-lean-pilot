# Every answer against the reference

Number of inputs on which the answer and the Python reference differ. Written by `run.sh`.

| | Rule | Inputs (chosen + random) | Opus | Sonnet | Haiku |
|---|---|---|---|---|---|
| t01 | BIP 66, strict DER signature encoding | 126 + 1106 | 0 | 3 | 0 |
| t02 | BIP 65, OP_CHECKLOCKTIMEVERIFY | 504 + 936 | 0 | 0 | 0 |
| t03 | BIP 112, OP_CHECKSEQUENCEVERIFY | 2600 + 999 | 0 | 0 | 0 |
| t04 | BIP 68, relative lock-time | 515 + 1203 | 0 | 14 | 14 |
| t05 | BIP 113, median time past and transaction finality | 611 + 1365 | 0 | 0 | 0 |
| t06 | BIP 141, witness program | 156 + 890 | 0 | 0 | 0 |
| t07 | BIP 341, structure of a taproot spend | 268 + 659 | 0 | 0 | 0 |
| t08 | BIP 342, decoding a tapscript | 378 + 212 | 0 | 0 | 0 |
| t09 | BIP 342, signature operation budget | 1024 + 1167 | 0 | 0 | 0 |
| t10 | BIP 173 and BIP 350, segwit addresses | 333 + 1243 | 0 | 0 | 0 |
| t11 | ZIP 208, Zcash block subsidy | 91 + 149 | 0 | 0 | 0 |
| t12 | ZIP 317, conventional fee | 1119 + 1464 | 0 | 0 | 0 |
| t13 | ZIP 203, transaction expiry | 340 + 657 | 0 | 0 | 260 |
| t14 | ZIP 321, amount values | 54 + 306 | 0 | 0 | 0 |
| t15 | ZIP 321, parameter keys | 188 + 669 | 0 | 28 | 0 |
| t16 | BIP 431, TRUC transactions | 160 + 429 | 0 | 0 | 0 |
| t17 | BIP 9, version bits | 254 + 1278 | 0 | 0 | 0 |
| t18 | BIP 34, height in the coinbase | 42 + 52 | 0 | 0 | 16 |
| t19 | BIP 94, testnet4 block rules | 819 + 1370 | 0 | 0 | 0 |
| t20 | BIP 54, timestamps and coinbase | 297 + 1363 | 0 | 0 | 0 |
| t21 | BIP 54, signature operation limit | 33 + 852 | 0 | 0 | 0 |
| t22 | BIP 360, spending a P2MR output | 200 + 558 | 0 | 0 | 0 |
| t23 | Ethereum consensus specification, justification and finalization | 371 + 1488 | 0 | 0 | 0 |
| t24 | Ethereum consensus specification (Electra), exit queue | 1190 + 1288 | 0 | 0 | 0 |
