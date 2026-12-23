"""The reference: every rule once more, in plain Python.

Written by an AI agent (a Claude model as well) from the rule texts, before it had seen any of the Lean
answers. It is a second reading of the text, not an authority. Where it differs from an answer, see
results/differences.md.

All functions take and return JSON-like values: byte strings are lists of numbers, `None` is Lean's `none`.
"""

import re
from fractions import Fraction

LOCKTIME_THRESHOLD = 500_000_000


def ceil_div(a, b):
    return -(-a // b)


def t01_strict_der(sig):
    """BIP 66. Format: 0x30 [total] 0x02 [R length] [R] 0x02 [S length] [S] [sighash]."""
    size = len(sig)
    if size < 9 or size > 73:
        return False
    if sig[0] != 0x30 or sig[1] != size - 3 or sig[2] != 0x02:
        return False
    r_size = sig[3]
    if r_size == 0 or 5 + r_size >= size or sig[4 + r_size] != 0x02:
        return False
    s_size = sig[5 + r_size]
    if s_size == 0 or r_size + s_size + 7 != size:
        return False
    for start, length in ((4, r_size), (6 + r_size, s_size)):
        if sig[start] & 0x80:
            return False  # negative
        if length > 1 and sig[start] == 0 and not sig[start + 1] & 0x80:
            return False  # a zero byte in front that is not needed
    return True


def t02_check_lock_time(top, lock_time, sequence):
    """BIP 65."""
    if top is None or top < 0:
        return False
    if (top < LOCKTIME_THRESHOLD) != (lock_time < LOCKTIME_THRESHOLD):
        return False
    return top <= lock_time and sequence != 0xFFFFFFFF


def t03_check_sequence(top, tx_version, sequence):
    """BIP 112 with the masks of BIP 68: bit 31 disables, bit 22 is the type, the low 16 bits the value."""
    if top is None or top < 0:
        return False
    if top >> 31 & 1:
        return True
    if tx_version < 2 or sequence >> 31 & 1:
        return False
    if (top >> 22 & 1) != (sequence >> 22 & 1):
        return False
    return (top & 0xFFFF) <= (sequence & 0xFFFF)


def t04_relative_lock(tx_version, sequence, coin_height, spend_height, coin_mtp, spend_mtp):
    """BIP 68."""
    if tx_version < 2 or sequence >> 31 & 1:
        return True
    value = sequence & 0xFFFF
    if sequence >> 22 & 1:
        return spend_mtp >= coin_mtp + 512 * value
    return spend_height >= coin_height + value


def t05_final_with_median_time(lock_time, height, previous_times, sequences):
    """BIP 113."""
    window = sorted(previous_times[:11])
    median = window[len(window) // 2]
    limit = height if lock_time < LOCKTIME_THRESHOLD else median
    if lock_time == 0 or lock_time < limit:
        return True
    return all(sequence == 0xFFFFFFFF for sequence in sequences)


def t06_witness_program(script):
    """BIP 141."""
    if not 4 <= len(script) <= 42:
        return 0
    if script[0] != 0 and not 0x51 <= script[0] <= 0x60:
        return 0
    if script[1] != len(script) - 2:
        return 0
    if script[0] != 0:
        return 4
    return {20: 1, 32: 2}.get(script[1], 3)


def t07_taproot_structure(witness):
    """BIP 341."""
    stack = list(witness)
    if not stack:
        return 0
    if len(stack) >= 2 and stack[-1][:1] == [0x50]:
        stack.pop()  # the annex
    if len(stack) == 1:
        signature = stack[0]
        if len(signature) == 64:
            return 1
        allowed = (0x01, 0x02, 0x03, 0x81, 0x82, 0x83)
        return 1 if len(signature) == 65 and signature[64] in allowed else 0
    control = stack[-1]
    if len(control) < 33 or (len(control) - 33) % 32 or (len(control) - 33) // 32 > 128:
        return 0
    return 2 if control[0] & 0xFE == 0xC0 else 3


OP_SUCCESS = {
    80, 98, *range(126, 130), *range(131, 135), 137, 138, 141, 142, *range(149, 154), *range(187, 255),
}  # fmt: skip


def t08_tapscript_decoding(script):
    """BIP 342."""
    at = 0
    while at < len(script):
        opcode = script[at]
        at += 1
        if opcode in OP_SUCCESS:
            return 1
        if 1 <= opcode <= 75:
            push = opcode
        elif 76 <= opcode <= 78:
            width = {76: 1, 77: 2, 78: 4}[opcode]
            if at + width > len(script):
                return 0
            push = int.from_bytes(bytes(script[at : at + width]), "little")
            at += width
        else:
            continue
        if at + push > len(script):
            return 0
        at += push
    return 2


def compact_size_length(n):
    return 1 if n < 253 else 3 if n < 65536 else 5


def t09_signature_budget(item_sizes, signature_sizes):
    """BIP 342: 50 plus the serialized witness size, minus 50 for each non-empty signature."""
    budget = 50 + compact_size_length(len(item_sizes))
    budget += sum(compact_size_length(size) + size for size in item_sizes)
    return budget - 50 * sum(1 for size in signature_sizes if size) >= 0


BECH32_ALPHABET = "qpzry9x8gf2tvdw0s3jn54khce6mua7l"
BECH32_CONST = 1
BECH32M_CONST = 0x2BC830A3


def bech32_polymod(values):
    generator = [0x3B6A57B2, 0x26508E6D, 0x1EA119FA, 0x3D4233DD, 0x2A1462B3]
    checksum = 1
    for value in values:
        top = checksum >> 25
        checksum = (checksum & 0x1FFFFFF) << 5 ^ value
        for i in range(5):
            checksum ^= generator[i] if top >> i & 1 else 0
    return checksum


def expand_prefix(prefix):
    return [ord(c) >> 5 for c in prefix] + [0] + [ord(c) & 31 for c in prefix]


def t10_segwit_address(expected_prefix, address):
    """BIP 173 and BIP 350."""
    address = "".join(map(chr, address))
    expected_prefix = "".join(map(chr, expected_prefix))
    if any(not 33 <= ord(c) <= 126 for c in address):
        return None
    if address != address.lower() and address != address.upper():
        return None
    address = address.lower()
    separator = address.rfind("1")
    if separator < 1 or separator + 7 > len(address) or len(address) > 90:
        return None
    if any(c not in BECH32_ALPHABET for c in address[separator + 1 :]):
        return None
    prefix = address[:separator]
    data = [BECH32_ALPHABET.index(c) for c in address[separator + 1 :]]
    constant = bech32_polymod(expand_prefix(prefix) + data)
    if prefix != expected_prefix or constant not in (BECH32_CONST, BECH32M_CONST):
        return None
    data = data[:-6]
    if not data or data[0] > 16 or (constant == BECH32_CONST) != (data[0] == 0):
        return None
    bits = count = 0
    program = []
    for value in data[1:]:
        bits = bits << 5 | value
        count += 5
        if count >= 8:
            count -= 8
            program.append(bits >> count & 255)
            bits &= (1 << count) - 1
    if count > 4 or bits or not 2 <= len(program) <= 40:
        return None
    if data[0] == 0 and len(program) not in (20, 32):
        return None
    return [data[0], program]


def t11_block_subsidy(height):
    """ZIP 208."""
    slow_start_interval = 20_000
    slow_start_shift = slow_start_interval // 2
    max_subsidy = 1_250_000_000
    slow_start_rate = max_subsidy // slow_start_interval
    blossom = 653_600
    if height < slow_start_shift:
        return slow_start_rate * height
    if height < slow_start_interval:
        return slow_start_rate * (height + 1)
    if height < blossom:
        return max_subsidy // 2 ** ((height - slow_start_shift) // 840_000)
    halving = Fraction(blossom - slow_start_shift, 840_000) + Fraction(height - blossom, 1_680_000)
    return max_subsidy // (2 * 2 ** (halving.numerator // halving.denominator))


def t12_conventional_fee(
    revision, v7, tx_in_size, tx_out_size, legacy_in_size, pq_in_size, pq_outputs,
    joinsplits, spends_sapling, outputs_sapling, actions_orchard, actions_ironwood,
):  # fmt: skip
    """ZIP 317, revisions 0 to 3."""
    marginal_fee = 5000 if revision < 2 else 1000
    if v7:
        transparent = max(
            ceil_div(5 * legacy_in_size + pq_in_size, 800), ceil_div(tx_out_size + 42 * pq_outputs, 34)
        )
    else:
        transparent = max(ceil_div(tx_in_size, 150 if revision < 3 else 160), ceil_div(tx_out_size, 34))
    logical_actions = transparent + 2 * joinsplits + max(spends_sapling, outputs_sapling) + actions_orchard
    if revision >= 1:
        logical_actions += actions_ironwood
    return marginal_fee * max(2, logical_actions)


def t13_expiry(nu5, is_coinbase, expiry_height, block_height):
    """ZIP 203."""
    maximum = 499_999_999
    if is_coinbase:
        return expiry_height == block_height if nu5 else expiry_height <= maximum
    return expiry_height <= maximum and (expiry_height == 0 or block_height <= expiry_height)


def t14_amount(text):
    """ZIP 321."""
    match = re.fullmatch(r"([0-9]+)(?:\.([0-9]{1,8}))?", text)
    if not match:
        return None
    zatoshis = int(match[1]) * 10**8 + int((match[2] or "0").ljust(8, "0"))
    return zatoshis if zatoshis <= 21 * 10**14 else None


def t15_parameter_keys(keys):
    """ZIP 321. Parameter names are compared exactly, see results/differences.md."""
    seen, addresses, amounts, assets, others = set(), set(), set(), set(), set()
    for key in keys:
        match = re.fullmatch(r"([A-Za-z][A-Za-z0-9+-]*)(?:\.([1-9][0-9]{0,3}))?", key)
        if not match:
            return False
        name, index = match[1], match[2]
        if name.startswith("req-") and name != "req-asset":
            return False
        if (name, index) in seen:
            return False
        seen.add((name, index))
        (addresses if name == "address" else others).add(index)
        if name == "amount":
            amounts.add(index)
        if name == "req-asset":
            assets.add(index)
    return others <= addresses and not amounts & assets


def t16_truc(is_truc, vsize, ancestors):
    """BIP 431, rules 2 to 5."""
    if any(ancestor_is_truc != is_truc for ancestor_is_truc, _ in ancestors):
        return False
    if not is_truc:
        return True
    if len(ancestors) > 1 or any(descendants >= 1 for _, descendants in ancestors):
        return False
    return vsize <= (1000 if ancestors else 10_000)


def t17_version_bits(bit, start_time, timeout, threshold, periods):
    """BIP 9."""
    defined, started, locked_in, active, failed = range(5)
    state = defined
    for median_time, groups in periods:
        if state == defined:
            if median_time >= timeout:
                state = failed
            elif median_time >= start_time:
                state = started
        elif state == started:
            votes = sum(count for version, count in groups if version >> 29 == 1 and version >> bit & 1)
            if median_time >= timeout:
                state = failed
            elif votes >= threshold:
                state = locked_in
        elif state == locked_in:
            state = active
    return state


def t18_height_in_coinbase(height):
    """BIP 34, with the single-byte form for heights 1 to 16."""
    if height <= 16:
        return [80 + height]
    number = []
    while height:
        number.append(height & 255)
        height >>= 8
    if number[-1] & 0x80:
        number.append(0)  # room for the sign bit
    return [len(number)] + number


def t19_testnet4_block(height, time, previous_time, previous_median, bits, network_bits):
    """BIP 94."""
    if time <= previous_median:
        return False
    if height % 2016 == 0:
        return time >= previous_time - 600 and bits == network_bits
    return bits == (0x1D00FFFF if time > previous_time + 1200 else network_bits)


def t20_timestamps_and_coinbase(height, time, previous_time, period_first_time, cb_lock_time, cb_sequence):
    """BIP 54."""
    if height % 2016 == 0 and time < previous_time - 7200:
        return False
    if height % 2016 == 2015 and time < period_first_time:
        return False
    return cb_lock_time == height - 1 and cb_sequence != 0xFFFFFFFF


def count_sigops(opcodes):
    count, previous = 0, None
    for opcode in opcodes:
        if opcode in (172, 173):  # CHECKSIG, CHECKSIGVERIFY
            count += 1
        elif opcode in (174, 175):  # CHECKMULTISIG, CHECKMULTISIGVERIFY
            count += previous - 80 if previous is not None and 81 <= previous <= 96 else 20
        previous = opcode
    return count


def t21_sigop_limit(inputs):
    """BIP 54."""
    total = 0
    for script_sig, script_pub_key, redeem_script in inputs:
        total += count_sigops(script_sig) + count_sigops(script_pub_key)
        total += count_sigops(redeem_script) if redeem_script is not None else 0
    return total <= 2500


def t22_p2mr_spend(witness):
    """BIP 360."""
    stack = list(witness)
    if len(stack) < 2:
        return 0
    if stack[-1][:1] == [0x50]:
        stack.pop()  # the annex
        if len(stack) < 2:
            return 0
    control = stack[-1]
    if not control or (len(control) - 1) % 32 or (len(control) - 1) // 32 > 128 or not control[0] & 1:
        return 0
    return 1 if control[0] & 0xFE == 0xC0 else 2


def t23_justification(
    current_epoch, old_previous_justified, old_current_justified, old_finalized, bits,
    total_active, previous_target, current_target,
):  # fmt: skip
    """Ethereum consensus specification, phase 0."""
    if current_epoch <= 1:
        return [old_previous_justified, old_current_justified, old_finalized, bits]
    current_justified, finalized = old_current_justified, old_finalized
    bits = [False] + bits[:3]
    if previous_target * 3 >= total_active * 2:
        current_justified = current_epoch - 1
        bits[1] = True
    if current_target * 3 >= total_active * 2:
        current_justified = current_epoch
        bits[0] = True
    if all(bits[1:4]) and old_previous_justified + 3 == current_epoch:
        finalized = old_previous_justified
    if all(bits[1:3]) and old_previous_justified + 2 == current_epoch:
        finalized = old_previous_justified
    if all(bits[0:3]) and old_current_justified + 2 == current_epoch:
        finalized = old_current_justified
    if all(bits[0:2]) and old_current_justified + 1 == current_epoch:
        finalized = old_current_justified
    return [old_current_justified, current_justified, finalized, bits]


def t24_exit_queue(current_epoch, earliest_exit_epoch, balance_to_consume, total_active, exit_balance):
    """Ethereum consensus specification, Electra."""
    gwei_per_eth = 10**9
    epoch = max(earliest_exit_epoch, current_epoch + 5)
    churn = max(128 * gwei_per_eth, total_active // 65536)
    churn = min(256 * gwei_per_eth, churn - churn % gwei_per_eth)
    left = churn if earliest_exit_epoch < epoch else balance_to_consume
    if exit_balance > left:
        more = (exit_balance - left - 1) // churn + 1
        epoch += more
        left += more * churn
    return [epoch, left - exit_balance]


REFERENCE = {name[:3]: function for name, function in list(globals().items()) if re.match(r"t\d\d_", name)}
