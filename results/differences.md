# Every difference, and what caused it

Five of the 24 rules had answers that differ. The labels are the reading of the AI agents that built this
pilot. No author of a rule text has confirmed them.

| Rule | Who differs from the other two | Shortest input that shows it | Label |
|---|---|---|---|
| t01, BIP 66 | Sonnet | the signature `30 06 02 01 00 02 01 01 00`, in which R is one zero byte | unclear text |
| t15, ZIP 321 | Sonnet | the parameter key `adDress.2` | unclear text |
| t13, ZIP 203 | Haiku | expiry height 1, block height 3 | model error, helped by an incomplete excerpt; and one unclear sentence |
| t18, BIP 34 | Haiku | block height 1 | model error, helped by a question without the chain |
| t04, BIP 68 | Opus (the other two are proved equal) | a coin spent at height 80 that was mined at height 999 | impossible input |

## t01: may a number in a signature be zero?

The comment in BIP 66 that describes the format asks for the shortest possible encoding of a positive integer,
and allows a zero byte at the start only in front of a byte with its highest bit set. Zero is not positive, so
Sonnet rejects a lone zero byte. The code below that comment in the same BIP accepts it,
because it only rules out a zero byte in front of another byte. The models were given the comment, not the code.
Opus and Haiku accept the byte. Haiku and Sonnet both name the conflict in their notes, from memory of the code.

Checked in: `bip-0066.mediawiki` at the commit in `data-sources.txt`.

## t15: is `Amount` the same parameter as `amount`?

ZIP 321 defines the parameter names in ABNF as described in RFC 5234. In that notation quoted text ignores upper
and lower case, so by the letter of the grammar `Amount=5` is an amount. Sonnet follows the letter. Opus and Haiku
compare names exactly, and Opus names the conflict in its notes.

Zcash's own Rust library compares exactly: `Amount=5` is an unknown parameter there, which a wallet may ignore.
Checked in: zcash/librustzcash at `d1b60ab`, `components/zip321/src/lib.rs`, function `to_indexed_param`.

## t13: a transaction after its expiry height

Haiku's answer never rejects an expired transaction. It checks the largest allowed expiry height and nothing else.
Comparing it with either other answer shows that at once.

Part of the blame lies with the question. The sentence of ZIP 203 that states the consensus rule stands in its
"Motivation" section, and the excerpt given to the models began after it. The excerpt speaks of removal from the
mempool and gives the block limit only in an example ("the last block that the transaction below could possibly
be included in is 3539"). Opus and Sonnet drew the rule from that, Haiku did not.

A second, smaller difference is about coinbase transactions before NU5. The ZIP says the field "is ignored" for
them, and also that the bound of 499999999 is removed for them from NU5 on. Haiku follows the first sentence and
accepts any value. Opus and Sonnet follow the second and keep the bound before NU5; both name it as an open point.
The node zcashd keeps the bound. Checked in: zcash/zcash at `558f686`, `src/main.cpp`,
`ContextualCheckTransaction`, "Rules that apply generally before NU5".

## t18: the height in the first 16 blocks

BIP 34 says that heights 1 to 16 must be written as one byte, `OP_1` to `OP_16`, on new chains that enforce the
rule from the start. On the main network the rule began much later, so every chain on which it applies at these
heights is a new one. Haiku writes two bytes. Its note gives the reason: the function has no argument for the
chain. The question could have been clearer.

## t04: a coin spent before it exists

With a relative lock of zero, Sonnet and Haiku answer "allowed" without looking at the heights, and Opus and the
reference compare them. The answers differ only if the spending block lies before the block of the coin, or if the
median time runs backwards. Neither can happen in a chain. The test inputs should not contain such cases, and the
description of the arguments should say so.
