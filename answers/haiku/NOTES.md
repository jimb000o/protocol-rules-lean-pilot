t01: A single 0x00 R or S byte is accepted as in Bitcoin Core, though the text says "positive integers"; a zero value passes the encoding check and fails later in ECDSA.
t03: The lock-time type and the 16-bit value are compared separately (bit 22 and the low 16 bits), and the version and sequence-disable checks only run when the stack value's disable flag is unset.
t04: A zero relative lock-time (mask 0x0000ffff) is treated as "any block" for both the time and the height type, without requiring the MTP to advance.
t05: The median for an even number of blocks is the upper middle element (index n/2 of the ascending sort), as in the reference GetMedianTimePast code.
t07: Witness stacks of one element after annex removal are key path only; the 65-byte signature rule rejects hash type 0x00, and leaf version 0xc0 returns 2 while every other leaf version returns 3.
t08: An OP_SUCCESS opcode returns 1 as soon as it is reached, even if a later push would fail to decode, as the text requires.
t10: The bech32 or bech32m checksum is chosen by the witness version (version 0 uses bech32), and an all-uppercase address is accepted and lowercased.
t11: Post-Blossom halving is one floor over the whole sum (ZIP 208 formula), so Halving(h) = (h + 633600) / 1680000 rather than two separately floored terms.
t12: The v7 rules apply only when rev = 3, and the v7 output size is tx_out plus 42 bytes per PQ output; Ironwood counts only from revision 1.
t13: Non-coinbase expiry heights have no lower bound, since the ZIP sets none; a coinbase before NU5 is accepted whatever its nExpiryHeight.
t15: A malformed key (bad name, a paramindex with a leading zero or a 0 index, or a name starting with "req-" other than req-asset) is rejected, and every non-address key needs an address with the same paramindex, including unknown parameters.
t17: The top-three-bits check (nVersion & 0xE0000000 == 0x20000000) is read as the text intends, not as the C operator-precedence reading; the state of the next block comes from folding over the completed periods.
t18: The general minimal-push encoding is used for every height, since the function has no chain argument; the single-byte OP_1..OP_16 form for signet or testnet4 is not produced.
t19: The median-time-past check (time > prevMTP) is applied to every block, and blocks that are not period starts use networkBits unless the 20-minute rule applies.
t21: "Immediately preceded by OP_1..OP_16" is checked against the previous listed opcode, since pushed data is omitted from the input.
t22: The control block's low bit must be 1, as the text requires, otherwise the spend fails.
t23: When currentEpoch is 0 or 1 the state is returned unchanged; checkpoint roots are not tracked, only epochs.
