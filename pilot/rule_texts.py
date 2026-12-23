"""Builds rules/tNN.md, the task files the models were given.

The rule texts belong to their authors and are not in this repository. `run.sh` downloads the source documents
at pinned commits into cache/, and this script cuts out the passages. `EXPECTED` is the SHA-256 of all 24 files
together, so a changed cut or source is noticed.
"""

import hashlib
import json
import re

from .lean import ROOT, RULES

EXPECTED = "343f89c4b039368fa19a2ba19376971ffeb46b8d5831fe875ef4cfadb5305419"


def read(name):
    return (ROOT / "cache" / name).read_text(encoding="utf-8")


def plain(text):
    """MediaWiki text without footnotes and images."""
    text = re.sub(r"<ref[^>/]*>.*?</ref>", "", text, flags=re.S)
    return re.sub(r"<img[^>]*>(</img>)?", "", text)


def lines(name, first, last):
    return plain("\n".join(read(name).split("\n")[first - 1 : last]))


def cut(text, start, end, skip_start=False):
    """From `start` up to `end`, the first `end` after it."""
    a = text.index(start)
    b = text.index(end, a + len(start))
    return text[a + (len(start) if skip_start else 0) : b]


def strict_der():
    # Only the comment that describes the format. The code below it in the BIP was left out.
    text = plain(read("bip-0066.mediawiki"))
    comment = cut(text, "    // Format: 0x30", "    // Minimum and maximum").strip()
    comment = "\n".join(line.strip().lstrip("/").strip() for line in comment.split("\n"))
    return (
        cut(text, "Every signature passed", "These operators all").strip()
        + "\n\nNote that this check tests a signature byte vector which includes the 1-byte sighash flag that "
        + "Bitcoin adds.\n\n" + comment
        + "\n\nThe total size (including the sighash byte) must be at least 9 and at most 73 bytes."
    )  # fmt: skip


def check_sequence():
    summary = cut(plain(read("bip-0112.mediawiki")), "==Summary==", "==Motivation==").rstrip()
    return summary + "\n\n--- from BIP 68 ---\n" + lines("bip-0068.mediawiki", 26, 54)


def median_time():
    return cut(plain(read("bip-0113.mediawiki")), "==Motivation==", "==Acknow").rstrip().split("==Example")[0]


def taproot_structure():
    text = plain(read("bip-0341.mediawiki"))
    return "\n\n".join([
        cut(text, "A Taproot output is a native SegWit output", "''q'' is referred to as").strip(),
        cut(text, "The parameter ''hash_type'' is an 8-bit", "* Using <code>SIGHASH_SINGLE</code> without").strip(),
        cut(text, "To validate a signature", "* Otherwise, fail").strip() + "\n* Otherwise, fail.",
    ])  # fmt: skip


def segwit_address():
    bech32 = cut(plain(read("bip-0173.mediawiki")), "===Bech32===", "===Compatibility===").strip()
    bech32m = cut(plain(read("bip-0350.mediawiki")), "===Bech32m===", "The following code demonstrates the checks")
    return bech32 + "\n\n--- BIP 350 ---\n" + bech32m.strip()


def conventional_fee():
    text = read("zip-0317.rst")
    revisions = text[text.index(".. _`Revision 0`:") :]
    revisions = revisions[: revisions.index("\n\n\n")] if "\n\n\n" in revisions else revisions[:3000]
    fee = cut(text, "Wallets implementing this specification SHOULD use a conventional fee", "Rationale for logical actions")
    return revisions.strip() + "\n\n" + fee.strip()


def payment_grammar():
    return cut(read("zip-0321.rst"), "The following syntax specification uses ABNF", "Purported ZIP 321 URIs").strip()


def amounts():
    return payment_grammar() + "\n\n" + cut(read("zip-0321.rst"), "ZEC Transfer Amount\n", "Query Keys\n").strip()


def parameter_keys():
    text = read("zip-0321.rst")
    meaning = cut(text, "A ZIP-321 URI represents a request", "Implementations SHOULD check that each instance")
    forward = cut(text, "Variables which are prefixed with a ``req-``", "Backward compatibility\n")
    return payment_grammar() + "\n\n" + meaning.strip() + "\n\n" + forward.strip()


def new_block_rules():
    return cut(read("bip-0054.md"), "For all blocks after activation", "## Rationale").strip()


def p2mr_spend():
    text = plain(read("bip-0360.mediawiki"))
    steps = cut(text, "===Script Validation===", "* The control block is ''1 + 32*m'", skip_start=True)
    return steps[1:] + "* The control block is ''1 + 32*m'' bytes, instead of ''33 + 32*m'' bytes."


def exit_queue():
    text = read("eth-electra.md")
    churn = cut(text, "def get_balance_churn_limit", "#### New `get_consolidation_churn_limit`")
    return (
        churn.replace("```python", "").replace("```", "").strip()
        + "\n\n" + cut(text, "def compute_exit_epoch_and_update_churn", "```").strip()
        + "\n\ndef compute_activation_exit_epoch(epoch: Epoch) -> Epoch:\n    \"\"\"\n    Return the epoch during "
        + "which validator activations and exits initiated in ``epoch`` take effect.\n    \"\"\"\n"
        + "    return Epoch(epoch + 1 + MAX_SEED_LOOKAHEAD)"
    )  # fmt: skip


def from_plain(name, start, end):
    return lambda: cut(plain(read(name)), start, end).strip()


TEXTS = {
    "t01": strict_der,
    "t02": lambda: cut(plain(read("bip-0065.mediawiki")), "==Summary==", "==Motivation==").rstrip(),
    "t03": check_sequence,
    "t04": lambda: lines("bip-0068.mediawiki", 26, 54),
    "t05": median_time,
    "t06": lambda: lines("bip-0141.mediawiki", 82, 110),
    "t07": taproot_structure,
    "t08": from_plain("bip-0342.mediawiki", "# The script as defined in BIP341", "# If the '''initial stack'''"),
    "t09": from_plain("bip-0342.mediawiki", "* '''Sigops limit'''", "* '''Stack + altstack"),
    "t10": segwit_address,
    "t11": lambda: cut(read("zip-0208.rst"), "Throughout the specification, rename",
                       "In section 7.8 (Payment of Founders").strip(),
    "t12": conventional_fee,
    "t13": lambda: cut(read("zip-0203.rst"), "Transactions will have a new field", "Wallet behavior and UI").strip(),
    "t14": amounts,
    "t15": parameter_keys,
    "t16": lambda: lines("bip-0431.mediawiki", 92, 140),
    "t17": lambda: from_plain("bip-0009.mediawiki", "# '''DEFINED''' is the first", "'''Implementation'''")() + "\n",
    "t18": lambda: cut(read("bip-0034.mediawiki"), "# Add height as the first item", "# 75% rule").strip(),
    "t19": lambda: lines("bip-0094.mediawiki", 35, 85),
    "t20": new_block_rules,
    "t21": new_block_rules,
    "t22": p2mr_spend,
    "t23": lambda: cut(read("eth-phase0.md"), "def process_justification_and_finalization", "####")
    .replace("```", "").strip(),
    "t24": exit_queue,
}  # fmt: skip


def main():
    rules = json.loads((ROOT / "rules.json").read_text(encoding="utf-8"))
    out = ROOT / "rules"
    out.mkdir(exist_ok=True)
    digest = hashlib.sha256()
    for rule in RULES:
        entry = rules[rule]
        text = (
            f"# {rule}: {entry['title']}\n\n## Signature\n\n```lean\n"
            f"def {rule} ({entry['parameters']}) : {entry['result']}\n```\n\n"
            f"## Arguments and result\n\n{entry['description']}\n\n## Rule text\n\n{TEXTS[rule]()}\n"
        )
        (out / f"{rule}.md").write_text(text, encoding="utf-8")
        digest.update(text.encode())
    if digest.hexdigest() != EXPECTED:
        raise SystemExit(f"rules/ is not what the models were given: {digest.hexdigest()}")
    print(f"Task files: {len(RULES)}, exactly as the models were given them")


if __name__ == "__main__":
    main()
