"""The inputs on which the Lean answers are compared with the reference.

`chosen_inputs()` holds the inputs picked by hand around the edges of each rule, with some random filling.
`random_inputs()` changes them at random. Both use fixed seeds, so every run sees the same inputs.
"""

import copy
import json
import random

from .reference import (
    BECH32_ALPHABET,
    BECH32M_CONST,
    LOCKTIME_THRESHOLD,
    bech32_polymod,
    ceil_div,
    compact_size_length,
    expand_prefix,
)  # fmt: skip

SIGNATURE = [9] * 64
ANNEX = [0x50, 1, 2]


def control_block(first, size):
    return [first] + [3] * (size - 1) if size else []


def ascii_codes(text):
    return [ord(c) for c in text]


def encode_address(prefix, data, constant):
    checksum = bech32_polymod(expand_prefix(prefix) + data + [0] * 6) ^ constant
    tail = [(checksum >> 5 * (5 - i)) & 31 for i in range(6)]
    return prefix + "1" + "".join(BECH32_ALPHABET[x] for x in data + tail)


def to_five_bits(data, padding=0):
    number, size = int.from_bytes(bytes(data), "big"), len(data) * 8
    missing = -size % 5
    number, size = number << missing | padding, size + missing
    return [number >> (size - 5 * (i + 1)) & 31 for i in range(size // 5)]


def t01(rng):
    """Well-formed signatures of many sizes, single damaged bytes, wrong lengths, 60 random damages."""

    def der(r, s, h=1):
        return [0x30, 4 + len(r) + len(s), 2, len(r)] + r + [2, len(s)] + s + [h]

    def num(n):
        b = [rng.randrange(256) for _ in range(n)]
        b[0] = rng.randrange(1, 128)
        return b

    v = []
    for a in (1, 2, 20, 31, 32, 33):
        for b in (1, 2, 21, 32, 33):
            v.append(der(num(a), num(b)))
    v += [
        der([0, 0x80] + num(5), num(6)),
        der([0, 0x7f] + num(5), num(6)),
        der(num(5), [0, 0x80]),
        der(num(5), [0, 0x7f]),
        der(num(5), [0, 0]),
        der([0, 0, 0x80], num(4)),
        der([0x80], num(4)),
        der(num(4), [0xff, 1]),
        der([1], [1]),
        der([1], [1], 0),
        der(num(33), num(33)),
        der(num(34), num(33)),
        der(num(33), num(34)),
        der(num(35), num(30))
    ]
    base = der(num(32), num(32))
    for i in (0, 1, 2, 3, 36, 37):
        for d in (1, -1):
            x = list(base)
            x[i] = (x[i] + d) % 256
            v.append(x)
    v += [
        base + [1], base[:-1], [0x30], [0x30, 5, 2, 1, 1, 2, 0, 1],
        der([], num(5)),
        der(num(5), []),
        der([], num(3)),
        der(num(3), []), [0x30, 6, 2, 1, 1, 2, 1, 1], [0x30, 6, 2, 3, 1, 1, 1, 2, 1],
        [0x30, 6, 2, 200, 1, 2, 1, 1, 1], [0x30, 7, 2, 1, 1, 2, 1, 1, 9, 1], [0x30, 6, 2, 1, 1, 2, 1, 1, 1]
    ]
    for _ in range(60):
        x = list(rng.choice(v[:44]))
        for _ in range(rng.randrange(1, 3)):
            x[rng.randrange(min(len(x), 6))] = rng.randrange(256)
        v.append(x)
    return [[x] for x in v if x]


def t02(rng):
    """Both sides of the height/time limit, 32-bit limits, items longer than 32 bits."""
    u = [
        0, 1, LOCKTIME_THRESHOLD - 2, LOCKTIME_THRESHOLD - 1, LOCKTIME_THRESHOLD, LOCKTIME_THRESHOLD + 1,
        0x7fffffff, 0xfffffffe, 0xffffffff, 0x100000000, 2**39 - 1
    ]
    return [[a, l, q] for a in [None, -1, -LOCKTIME_THRESHOLD] + u for l in u if l < 2**32
            for q in (0, 0xfffffffe, 0xffffffff, 0x80000000)]


def t03(rng):
    """All combinations of the disable bit, the type bit, unused bits and the 16-bit value."""
    tp = [
        None, -1, -(1 << 31), 0, 1, 5, 0xffff, 0x10000, 0x10005,
        0x3fffff, 1 << 22, (1 << 22) + 5, (1 << 22) + 0xffff, (1 << 22) + 0x10005, 1 << 23, (1 << 23) + 6,
        (1 << 30) + 5, (1 << 31) - 1, 1 << 31, (1 << 31) + 5, (1 << 31) + (1 << 22), 1 << 32, (1 << 32) + 5,
        (1 << 32) + (1 << 31), 2**39 - 1, 2**39 - 1 - (1 << 31)
    ]
    sq = [
        0, 1, 4, 5, 6, 0xffff, 0x10004, 0x10005, 1 << 22, (1 << 22) + 4, (1 << 22) + 5, (1 << 22) + 0xffff,
        (1 << 21) + 5, (1 << 23) + 5, (1 << 30) + 5, 1 << 31, (1 << 31) + 5, 0xffffffff, 0xfffffffe,
        0x7fffffff
    ]
    return [[a, vr, s] for a in tp for vr in (0, 1, 2, 3, 0xffffffff) for s in sq]


def t04(rng):
    """One below, exactly at and one above the lock, for heights and for times."""
    v = []
    for ver in (0, 1, 2, 3, 0xffffffff):
        for s in (0, 1, 10, 0xffff, 0x10000 + 10, (1 << 22), (1 << 22) + 1, (1 << 22) + 10,
                  (1 << 22) + (1 << 16) + 10, (1 << 23) + 10, (1 << 31) + 10, 0xffffffff, (1 << 22) + 0xffff):
            n = s & 0xffff
            for d in (-1, 0, 1):
                v.append([ver, s, 1000, max(1001, 1000 + n + d), 10**9, 10**9 + 512 * n + d])
                v.append([ver, s, 1000, 1000 + n + d if n else 1001, 10**9, 10**9 + 5])
                v.append([ver, s, 1000, 1001, 10**9, 10**9 + 512 * n + d])
    return v


def t05(rng):
    """Chains of 1 to 15 blocks; lock times around the median, around the height and at the limit."""
    v = []
    for n in (1, 2, 3, 4, 5, 10, 11, 12, 15):
        for k in range(5):
            tm = [1500000000 + 600 * (n - i) + rng.randrange(-2000, 2000) for i in range(n)]
            w = sorted(tm[:11])
            m = w[len(w) // 2]
            lo = w[(len(w) - 1) // 2]
            for lt in (0, 1, 99, 100, 101, LOCKTIME_THRESHOLD - 1, LOCKTIME_THRESHOLD, m - 1, m, m + 1, lo,
                       lo + 1, max(tm), tm[0]):
                v.append([
                    lt, 100, tm,
                    rng.choice([[0xffffffff], [0], [0xffffffff, 0xfffffffe], [0xffffffff, 0xffffffff], [1,
                                                                                                        2]])
                ])
    v += [[LOCKTIME_THRESHOLD - 1, LOCKTIME_THRESHOLD - 1, [1500000000], [0]],
          [LOCKTIME_THRESHOLD - 1, LOCKTIME_THRESHOLD, [1500000000], [0]],
          [LOCKTIME_THRESHOLD, 10**9, [LOCKTIME_THRESHOLD + 1], [0]],
          [LOCKTIME_THRESHOLD, 10**9, [LOCKTIME_THRESHOLD], [0]]]
    return v


def t06(rng):
    """Every first byte around the version opcodes, every size around 2, 20, 32 and 40."""
    v = [[]]
    for a in (0, 1, 0x4f, 0x50, 0x51, 0x52, 0x60, 0x61, 255):
        for L in (0, 1, 2, 3, 19, 20, 21, 31, 32, 33, 39, 40, 41, 75):
            v.append([a, L] + [7] * L)
    for a in (0, 0x51):
        for L in (2, 20, 32, 40):
            v += [[a, L] + [0] * (L - 1), [a, L] + [0] * (L + 1), [a, L]]
    v += [[0], [0x51], [0x76, 0xa9, 20] + [1] * 20 + [0x88, 0xac], [0xa9, 20] + [1] * 20 + [0x87],
          [0, 0x4c, 20] + [1] * 20]
    return [[x] for x in v]


def t07(rng):
    """Signature sizes and hash types, annexes, control blocks around every size limit."""
    v = [[], [[]], [SIGNATURE], [SIGNATURE + [0]], [SIGNATURE + [1]], [SIGNATURE + [2]], [SIGNATURE + [3]],
         [SIGNATURE + [4]], [SIGNATURE + [0x80]], [SIGNATURE + [0x81]], [SIGNATURE + [0x82]],
         [SIGNATURE + [0x83]], [SIGNATURE + [0x84]], [SIGNATURE[:63]], [SIGNATURE + [1, 1]],
         [SIGNATURE, ANNEX], [SIGNATURE + [1], ANNEX], [SIGNATURE + [0], [0x50]], [ANNEX], [[0x50]],
         [[0x50] + SIGNATURE[:63]], [[0x50] + SIGNATURE], [[0x50] + SIGNATURE[:63], ANNEX], [ANNEX, ANNEX],
         [SIGNATURE, ANNEX, ANNEX], [[], ANNEX], [[], []], [SIGNATURE, []], [[1], [], ANNEX]]
    for b0 in (0xc0, 0xc1, 0xc2, 0xc3, 0x50, 0x51, 0xfe, 0xff, 0, 0x66, 0xbf):
        for L in (32, 33, 34, 64, 65, 66, 97):
            v += [[[0x51], control_block(b0, L)], [[0x51], control_block(b0, L), ANNEX],
                  [SIGNATURE, [0x51], control_block(b0, L)]]
    for L in (33 + 32 * 127, 33 + 32 * 128, 33 + 32 * 129, 33 + 32 * 128 + 1):
        v += [[[0x51], control_block(0xc0, L)], [[0x51], control_block(0xc1, L), ANNEX]]
    return [[x] for x in v]


def t08(rng):
    """All 256 single opcodes, pushes that end exactly at, before and after the end."""
    v = [[]] + [[o] for o in range(256)]
    for o in (80, 126, 254, 186, 255, 187):
        v += [[1, o], [2, o], [o, 5], [5, o], [2, o, o], [1, o, o], [76, 1, o], [76, 2, o], [76, 1, o, o],
              [77, 1, 0, o], [77, 0, 1, o], [77, 1, 0, o, o], [78, 1, 0, 0, 0, o, o], [78, 1, 0, 0, 1, o],
              [0x51, o], [75] + [o] * 75, [75] + [o] * 74, [75] + [o] * 76]
    v += [[76], [76, 0], [77], [77, 0], [77, 0, 0], [78, 0, 0, 0], [78, 0, 0, 0, 0], [78, 0, 0, 0, 0, 80],
          [76, 0, 80], [76, 255] + [80] * 255, [76, 255] + [80] * 254, [77, 0, 1] + [80] * 256,
          [77, 0, 1] + [80] * 257, [0, 0, 0xac], [0x51, 0xae], [0x6a], [99]]
    return [[x] for x in v]


def t09(rng):
    """Witness sizes around the CompactSize limits, one signature below, at and above the budget."""
    v = []
    for it in ([1, 33], [64, 34, 33], [0, 33], [252, 33], [253, 33], [254, 33], [1] * 252 + [33],
               [1] * 251 + [33], [65535, 33], [65536, 33], [16, 33], [17, 33], [13, 34], [14, 33], []):
        b = 50 + compact_size_length(len(it)) + sum(compact_size_length(x) + x for x in it)
        n = b // 50
        for k in (0, 1, n - 1, n, n + 1):
            if 0 <= k < 1500: v += [[it, [64] * k], [it, [65] * k + [0] * 3], [it, ([0] + [1]) * k]]
    for w in range(40, 62):
        v.append([[w - 2], [64] * 2])
        v.append([[w - 2, 0], [64] * 2])
    for w in range(90, 104):
        v.append([[w - 2], [64] * 3])
    # Every remainder of the budget, so that a CompactSize that is off by one size changes a result.
    for front in ([252], [253], [254], [65535], [65536], [1] * 251, [1] * 252, [1] * 253):
        for last in range(1, 51):
            items = front + [last]
            budget = 50 + compact_size_length(len(items)) + sum(compact_size_length(x) + x for x in items)
            v += [[items, [64] * (budget // 50)], [items, [64] * (budget // 50 + 1)]]
    return v


def t10(rng):
    """The published test addresses of BIP 350 and addresses built for every version and size limit."""
    A = []
    off = [
        "BC1QW508D6QEJXTDG4Y5R3ZARVARY0C5XW7KV8F3T4",
        "tb1qrp33g0q5c5txsp9arysrx4k6zdkfs4nce4xj0gdcccefvpysxf3q0sl5k7",
        "bc1pw508d6qejxtdg4y5r3zarvary0c5xw7kw508d6qejxtdg4y5r3zarvary0c5xw7kt5nd6y", "BC1SW50QGDZ25J",
        "bc1zw508d6qejxtdg4y5r3zarvaryvaxxpcs",
        "tb1qqqqqp399et2xygdj5xreqhjjvcmzhxw4aywxecjdzew6hylgvsesrxh6hy",
        "tb1pqqqqp399et2xygdj5xreqhjjvcmzhxw4aywxecjdzew6hylgvsesf3hn0c",
        "bc1p0xlxvlhemja6c4dqv22uapctqupfhlxm9h8z3k2e72q4k9hcz7vqzk5jj0",
        "tc1p0xlxvlhemja6c4dqv22uapctqupfhlxm9h8z3k2e72q4k9hcz7vq5zuyut",
        "bc1p0xlxvlhemja6c4dqv22uapctqupfhlxm9h8z3k2e72q4k9hcz7vqh2y7hd",
        "tb1z0xlxvlhemja6c4dqv22uapctqupfhlxm9h8z3k2e72q4k9hcz7vqglt7rf",
        "BC1S0XLXVLHEMJA6C4DQV22UAPCTQUPFHLXM9H8Z3K2E72Q4K9HCZ7VQ54WELL",
        "bc1qw508d6qejxtdg4y5r3zarvary0c5xw7kemeawh",
        "tb1q0xlxvlhemja6c4dqv22uapctqupfhlxm9h8z3k2e72q4k9hcz7vq24jc47",
        "bc1p38j9r5y49hruaue7wxjce0updqjuyyx0kh56v8s25huc6995vvpql3jow4",
        "BC130XLXVLHEMJA6C4DQV22UAPCTQUPFHLXM9H8Z3K2E72Q4K9HCZ7VQ7ZWS8R", "bc1pw5dgrnzv",
        "bc1p0xlxvlhemja6c4dqv22uapctqupfhlxm9h8z3k2e72q4k9hcz7v8n0nx0muaewav253zgeav",
        "BC1QR508D6QEJXTDG4Y5R3ZARVARYV98GJ9P",
        "tb1p0xlxvlhemja6c4dqv22uapctqupfhlxm9h8z3k2e72q4k9hcz7vq47Zagq",
        "bc1p0xlxvlhemja6c4dqv22uapctqupfhlxm9h8z3k2e72q4k9hcz7v07qwwzcrf",
        "tb1p0xlxvlhemja6c4dqv22uapctqupfhlxm9h8z3k2e72q4k9hcz7vpggkg4j", "bc1gmk9yu"
    ]
    for s in off:
        A += [('bc', s), ('tb', s)]
    for ver in (0, 1, 2, 16, 17, 31):
        for L in (1, 2, 3, 4, 5, 20, 21, 32, 33, 39, 40, 41):
            pr = [rng.randrange(256) for _ in range(L)]
            for con in (1, BECH32M_CONST):
                A.append(('bc', encode_address('bc', [ver] + to_five_bits(pr), con)))
            r = -L * 8 % 5
            if r:
                A.append(
                    ('bc', encode_address('bc', [ver] + to_five_bits(pr, 1),
                                          1 if ver == 0 else BECH32M_CONST)))
            A.append(
                ('tb', encode_address('tb', [ver] + to_five_bits(pr) + [0],
                                      1 if ver == 0 else BECH32M_CONST)))
    g = encode_address('bc', [1] + to_five_bits([5] * 32), BECH32M_CONST)
    A += [('bc', g.upper()), ('bc', g[:10] + g[10:].upper()), ('bc', 'Bc' + g[2:]),
          ('bc', g[:-1] + ('q' if g[-1] != 'q' else 'p')), ('bc', g + ' '), ('bc', ' ' + g), ('bc', ''),
          ('bc', '1'), ('bc', 'bc1'), ('bc', g[2:]), ('tb', g), ('bc', g.replace('1', 'l', 1)),
          ('bc', encode_address('bc', [], 1)), ('bc', encode_address('bc', [], BECH32M_CONST)),
          ('bc', encode_address('bc1', [1] + to_five_bits([5] * 32), BECH32M_CONST)),
          ('bc', g[:20] + 'b' + g[21:]), ('bc', g[:20] + chr(127) + g[21:]), ('bc', g[:20] + 'é' + g[21:])]
    return [[ascii_codes(h), ascii_codes(a)] for h, a in A]


def t11(rng):
    """Every change of the formula and every halving, one block before and at it."""
    return [[h] for h in (0, 1, 9999, 10000, 10001, 19999, 20000, 20001, 653599, 653600, 653601, 849999,
                          850000, 1046399, 1046400, 1046401, 1493600, 2333599, 2333600, 2726399, 2726400,
                          2726401, 4406399, 4406400, 4406401, 6086400, 53646400, 52806400, 51126399, 51126400)
            ] + [[1046400 + 1680000 * k + d] for k in range(0, 34) for d in (-1, 0)]


def t12(rng):
    """All four revisions, sizes around each rounding step, counts for each pool."""
    v = []
    E = [0, 1, 2, 3]
    for rev in (0, 1, 2, 3):
        for ti in (0, 1, 149, 150, 151, 159, 160, 161, 299, 300, 301, 320, 321, 800):
            for to in (0, 33, 34, 35, 68, 69, 102):
                v.append([rev, False, ti, to, 0, 0, 0, 0, 0, 0, 0, 0])
        for _ in range(80):
            v.append([
                rev, False,
                rng.choice([0, 149, 161, 450]),
                rng.choice([0, 34, 69, 200]), 0, 0, 0,
                rng.choice(E),
                rng.choice(E),
                rng.choice(E),
                rng.choice(E),
                rng.choice(E)
            ])
    for T_, P_ in ((179, 1505), (179, 1506), (0, 0), (160, 0), (161, 0), (320, 0), (0, 800), (0, 801), (0,
                                                                                                        1600),
                   (1, 795), (1, 796), (480, 800), (100, 300), (100, 301), (480, 1), (479, 5), (479, 6)):
        for to in (0, 34, 68, 69, 60, 61):
            for q in (0, 1, 2, 5):
                v.append([
                    3, True, 0, to, T_, P_, q, 0,
                    rng.choice(E),
                    rng.choice(E),
                    rng.choice(E),
                    rng.choice(E)
                ])
    return v


def t13(rng):
    """Before and after NU5, coinbase and not, heights around the expiry and the maximum."""
    v = []
    X = 499999999
    for nu in (False, True):
        for e in (0, 1, 99, 100, 101, X - 1, X, X + 1, 2**32 - 1):
            for h in (1, 99, 100, 101, 102, X - 1, X, X + 1, X + 2, 2**32 - 1):
                v.append([nu, False, e, h])
                (nu or e <= X) and v.append([nu, True, e, h])
    return v


def t14(rng):
    """Leading zeros, eight and nine decimals, the 21 million limit, signs, non-ASCII digits."""
    return [[s] for s in [
        '50.00', '50', '050', '0.5', '00.500', '50,000.00', '50,00', '50.', '.5', '0.123456789', '0.12345678',
        '21000000', '21000000.0', '21000000.00000000', '21000000.00000001', '20999999.99999999', '21000001',
        '021000000', '0000000000000000000021000000.0', '', '.', '0', '0.0', '00', '-1', '+1', '1e3', ' 1',
        '1 ', '1..2', '1.2.3', '1.000000000', '1.00000000', '0.00000001', '0.000000010', '0.1a', 'a', '1_000',
        '１', '٣', '1.٣', '0x10', '1.5.', '1,5', '99999999999999999999', '1%30', '1\n', '1.\n', '0.00000000',
        '2100000000000000', '1.1', '1.10', '1.01', '1.00000010'
    ]]


def t15(rng):
    """Hand-picked keys for each sentence of the text, 150 random combinations."""
    K = [
        'address', 'address.1', 'amount', 'amount.1', 'memo', 'label', 'message', 'req-asset', 'req-asset.1',
        'address.2', 'foo', 'foo.1', 'bar', 'address.9999', 'amount.9999', 'memo.2'
    ]
    v = [['address'], ['address', 'amount'], ['amount', 'address'], ['amount'], ['address', 'amount.1'],
         ['address.1', 'amount.1', 'address'], ['address.0', 'amount.0'], ['address.01'], ['address.10000'],
         ['address.9999'], ['address.1000', 'memo.1000'], ['address.'], ['address', 'address'],
         ['address.1', 'address.1'], ['address', 'address.1'], ['address', 'amount', 'amount'],
         ['address.1', 'amount.1', 'amount.1'], ['address', 'amount', 'req-asset'],
         ['address', 'address.1', 'amount', 'req-asset.1'], ['address.1', 'req-asset.1', 'amount.1'],
         ['address', 'req-foo'], ['address', 'req-asset'], ['address', 'req-address'], ['address', 'req-'],
         ['address', 'foo'], ['address', 'foo', 'foo'], ['address', 'foo.1'], ['address.1', 'foo.1', 'foo.2'],
         ['foo'], ['address', 'foo', 'foo.1', 'address.1'], ['address', 'f_o'], ['address', '1foo'],
         ['address', 'f+o-1'], ['address', ''], ['address', 'a.b'], ['address', 'a.1.1'], ['address', '-foo'],
         ['address', 'foo.0'], ['address', 'reqfoo'], ['address', 'requ-foo'],
         ['address', 'memo', 'memo.1', 'address.1'],
         ['address.1', 'address.2', 'label.2', 'label.1', 'message.2'], ['address.1', 'label.1 '],
         ['address', 'lab%65l'], ['address', 'féo'], ['address.1', 'amount.1', 'amount.01'],
         ['address', 'foo.12345'], ['address.10', 'amount.1'], ['address.10', 'amount.10'],
         ['address', 'req-asset.1'], ['address', 'amount', 'memo', 'label', 'message', 'x'], ['address.١']]
    for _ in range(150):
        ks = rng.sample(K, rng.randrange(1, 7))
        v.append(ks)
    return [[x] for x in v]


def t16(rng):
    """Sizes around both limits, ancestors of every kind."""
    v = []
    for tr in (True, False):
        for vs in (1, 999, 1000, 1001, 9999, 10000, 10001, 100000):
            for an_ in ([], [[True, 0]], [[True, 1]], [[False, 0]], [[False, 1]], [[True, 0], [True, 0]],
                        [[True, 0], [True, 1]], [[False, 0], [False, 3]], [[True, 0], [False, 0]], [[True,
                                                                                                     2]]):
                v.append([tr, vs, an_])
    return v


def t17(rng):
    """260 random histories with counts around the threshold and versions with wrong top bits."""
    v = []
    T0 = 0x20000000
    for _ in range(260):
        bit = rng.choice([0, 1, 28])
        th = rng.choice([1916, 1512])
        ps = []
        m = 0
        for i in range(rng.randrange(0, 8)):
            m += rng.choice([0, 50, 100, 150])
            k = rng.choice([th - 1, th, th + 1, 2016, 0, 1000])
            good = rng.choice([T0 | 1 << bit, T0 | 1 << bit | 2, 0x3fffffff])
            bad = rng.choice([
                1 << bit, T0, 0x40000000 | 1 << bit, 0x60000000 | 1 << bit, 0xffffffff, 0xa0000000 | 1 << bit,
                4
            ])
            ps.append([m, [[good, k], [bad, 2016 - k]]] if rng.random() <
                      .8 else [m, [[good, k // 2], [bad, 2016 - k], [T0 | 1 << bit, k - k // 2]]])
        v.append([bit, rng.choice([0, 100, 150]), rng.choice([200, 300, 400, 100]), th, ps])
    return v


def t18(rng):
    """Small heights and every change in the number of bytes."""
    return [[h] for h in list(range(1, 20)) + [
        75, 76, 127, 128, 129, 255, 256, 257, 32767, 32768, 32769, 65535, 65536, 227835, 840000, 2**23 -
        1, 2**23, 2**23 + 1, 2**24 - 1, 2**24, 2**31 - 1, 2**31, 2**32 - 1
    ]]


def t19(rng):
    """First, last and middle blocks of a period, times around each limit, three difficulties."""
    v = []
    NB = 0x1b0ff0f0
    MD = 0x1d00ffff
    for h in (1, 2015, 2016, 2017, 4032, 4031, 1008):
        for d in (-601, -600, -599, 0, 1, 1199, 1200, 1201, 5000):
            for mt in (10**9 - 10000, 10**9 + d - 1, 10**9 + d, 10**9 + d + 1):
                for b in (NB, MD, 0x1b0ff0f1):
                    v.append([h, 10**9 + d, 10**9, mt, b, NB])
            v.append([h, 10**9 + d, 10**9, 10**9 - 9999, MD, MD])
    return v


def t20(rng):
    """First and last blocks of a period, times around each limit, coinbase fields."""
    v = []
    for h in (1, 2, 2014, 2015, 2016, 2017, 4030, 4031, 4032, 4033):
        for d in (-7201, -7200, -7199, -601, 0, 5):
            for pf in (10**9 + d - 1, 10**9 + d, 10**9 + d + 1):
                v.append([h, 10**9 + d, 10**9, pf, h - 1, 0])
        for cl in (h - 1, h, h + 1, 0):
            for cq in (0, 0xfffffffe, 0xffffffff):
                v.append([h, 10**9 + 1, 10**9, 10**9, cl, cq])
    return v


def t21(rng):
    """Transactions with exactly 2500 and 2501 operations, counted in every way the text allows."""
    v = [[[]]]
    CM, CV = 174, 175
    v += [[[[[], [172] * 2500, None]]], [[[[], [172] * 2501, None]]], [[[[], [173] * 2500, None]]],
          [[[[], [CM] * 125, None]]], [[[[], [CM] * 125 + [172], None]]], [[[[], [82, CM] * 1250, None]]],
          [[[[], [82, CM] * 1250 + [172], None]]], [[[[], [96, CV] * 156 + [172] * 4, None]]],
          [[[[], [96, CV] * 156 + [172] * 5, None]]], [[[[82], [CM] + [172] * 2480, None]]],
          [[[[82], [CM] + [172] * 2481, None]]], [[[[82], [CM] + [172] * 2498, None]]],
          [[[[82], [CM] + [172] * 2499, None]]], [[[[], [96], [CM] + [172] * 2480]]],
          [[[[], [96], [CM] + [172] * 2481]]], [[[[], [96], [CM] + [172] * 2485]]],
          [[[[], [80, CM] + [172] * 2480, None]]], [[[[], [80, CM] + [172] * 2481, None]]],
          [[[[], [0, CM] + [172] * 2481, None]]], [[[[], [97, CM] + [172] * 2481, None]]],
          [[[[], [81, 97, CM] + [172] * 2481, None]]], [[[[], [81, CM] + [172] * 2499, None]]],
          [[[[], [81, CM] + [172] * 2500, None]]], [[[[], [81, CM, CM] + [172] * 2479, None]]],
          [[[[], [81, CM, CM] + [172] * 2480, None]]], [[[[172] * 1000, [172] * 1000, [172] * 500]]],
          [[[[172] * 1000, [172] * 1000, [172] * 501]]], [[[[172] * 1250, [], None], [[], [172] * 1250,
                                                                                      None]]],
          [[[[172] * 1250, [], None], [[], [172] * 1251, None]]],
          [[[[82], [], None], [[], [CM] + [172] * 2481, None]]], [[[[],
                                                                    [174 - 2, 186] + [172] * 2499, None]]],
          [[[[], [171, 176] * 2000, None]]]]
    return [[x[0]] for x in v[1:]] + [[[]]]


def t22(rng):
    """Control blocks of every size around the limits, annexes, odd and even first bytes."""
    v = [[], [[]], [[1]], [ANNEX], [[0x51], []], [[], []], [[0x51], ANNEX], [[0x51], [0x50]], [ANNEX, ANNEX],
         [[0x51], [0xc1], ANNEX], [[0xc1], ANNEX], [[0x51], ANNEX, ANNEX], [[0x51], [0xc1], [0x50]],
         [[1], [0x51], ANNEX], [[0x51], [], ANNEX], [[1], [2], []]]
    for b0 in (0xc0, 0xc1, 0xc2, 0xc3, 0x50, 0x51, 0xfe, 0xff, 0, 1):
        for L in (1, 2, 32, 33, 34, 65):
            v += [[[0x51], control_block(b0, L)], [[0x51], control_block(b0, L), ANNEX],
                  [SIGNATURE, [0x51], control_block(b0, L)]]
    for L in (1 + 32 * 127, 1 + 32 * 128, 1 + 32 * 129, 33 + 32 * 128):
        v += [[[0x51], control_block(0xc1, L)], [[0x51], control_block(0xc3, L), ANNEX]]
    return [[x] for x in v]


def t23(rng):
    """Epochs 0 to 10, targets one below, at and above two thirds, random history bits."""
    v = []
    for ce0 in (0, 1, 2, 3, 4, 10):
        for _ in range(90 if ce0 > 1 else 8):
            cj = max(0, ce0 - rng.choice([1, 1, 2, 2, 3, 4]))
            pj = max(0, min(cj, ce0 - rng.choice([1, 2, 2, 3, 3, 4])))
            tot = rng.choice([3, 300, 301, 302, 32 * 10**9])
            lim = ceil_div(2 * tot, 3)
            v.append([
                ce0, pj, cj,
                max(0, pj - 1), [rng.random() < .7 for _ in range(4)], tot,
                rng.choice([0, lim - 1, lim, lim, tot]),
                rng.choice([0, lim - 1, lim, lim, tot])
            ])
    return v


def t24(rng):
    """Totals around both churn limits, exits around one, two and three epochs of churn."""
    v = []
    G = 10**9
    for ta in (G, 128 * G * 65536, 129 * G * 65536 - 1, 129 * G * 65536, 200 * G * 65536 + 77 * 65536 * 10**6,
               256 * G * 65536, 300 * G * 65536):
        c = min(256 * G, max(128 * G, ta // 65536) // G * G)
        for ee in (0, 104, 105, 106, 200):
            for bc in (0, 1, 32 * G, c):
                for x in (1, 32 * G, bc, bc + 1, c - 1, c, c + 1, c + bc, c + bc + 1, 2 * c, 3 * c + 5):
                    if x: v.append([100, ee, bc, ta, x])
    return v


def without_repeats(cases):
    return list({json.dumps(case): case for case in cases}.values())


def chosen_inputs():
    rng = random.Random(20261223)
    # one generator for all rules, in this order
    return {f"t{i:02}": without_repeats(globals()[f"t{i:02}"](rng)) for i in range(1, 25)}


INTERESTING = [0, 1, 2, 80, 81, 96, 97, 172, 174, 0xc0, 0xc1, 255]
SIGOP_CODES = [0, 80, 81, 82, 96, 97, 172, 173, 174, 175]


def vary(value, rng):
    """Change a JSON-like value a little, or leave it as it is."""
    if isinstance(value, bool):
        return rng.random() < .5
    if isinstance(value, int):
        r = rng.random()
        if r < .55:
            return value
        return max(0, value + rng.choice([-1, 1, -2, 2])) if r < .85 else rng.choice(INTERESTING)
    if value is None:
        return None if rng.random() < .7 else rng.choice(INTERESTING)
    if isinstance(value, str):
        if not value or rng.random() < .5:
            return value
        i = rng.randrange(len(value))
        extra = "aA.019-+rRqeQ"
        return rng.choice([
            value[:i] + rng.choice(extra) + value[i:], value[:i] + value[i + 1:],
            value[:i] + value[i].swapcase() + value[i + 1:]
        ])
    return [vary(e, rng) if rng.random() < (.4 if len(value) < 8 else 3 / len(value)) else e for e in value]


def vary_opcodes(inputs, rng):
    """For t21: add or remove a few opcodes, so that the count moves around the limit of 2500."""
    inputs = copy.deepcopy(inputs)
    for scripts in inputs:
        for _ in range(rng.randrange(4)):
            script = scripts[rng.randrange(3)]
            if script is None:
                continue
            at = rng.randrange(len(script) + 1)
            if script and rng.random() < .5:
                del script[at:at + rng.randrange(1, 3)]
            else:
                script[at:at] = rng.choices(SIGOP_CODES, k=rng.randrange(1, 4))
    return inputs


def fits_description(t, w, original):
    """Repair or refuse a varied input that the description of the arguments rules out."""
    if t in ("t01", "t06", "t08", "t10"):
        if any(isinstance(e, list) and any(isinstance(b, int) and b > 255 for b in e) for e in w):
            return False
    if t in ("t07", "t22"):
        return not any(b > 255 for e in w[0] for b in e)
    if t == "t01":
        return bool(w[0])
    if t == "t04":
        return w[5] >= w[4]
    if t == "t05":
        return bool(w[2]) and bool(w[3])
    if t == "t12":
        if w[1]:
            w[0], w[2] = 3, 0
        else:
            w[4] = w[5] = w[6] = 0
        w[0] = min(3, w[0])
    if t == "t17":
        w[0] = original[0]
    if t in ("t18", "t19", "t20"):
        return w[0] >= 1
    if t == "t23":
        w[4] = (w[4] + [False] * 4)[:4]
    if t == "t24":
        return w[4] != 0 and w[3] != 0
    return True


def random_inputs(chosen, tries=1500):
    """Varied copies of the chosen inputs. Each input is listed once and none repeats a chosen one."""
    rng = random.Random(99)
    rng_opcodes = random.Random(21)
    result = {}
    for t, cases in chosen.items():
        small = [case for case in cases if len(json.dumps(case)) < 3000]
        result[t] = []
        seen = {json.dumps(case) for case in cases}
        for _ in range(tries):
            original = copy.deepcopy(rng.choice(small))
            varied = [vary(e, rng) for e in original]
            if t == "t21":
                varied = [vary_opcodes(rng_opcodes.choice(cases)[0], rng_opcodes)]
            if fits_description(t, varied, original) and json.dumps(varied) not in seen:
                seen.add(json.dumps(varied))
                result[t].append(varied)
    return result
