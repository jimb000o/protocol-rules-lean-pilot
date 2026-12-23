# Protocol rules in Lean, written three times

A small pilot. Three AI models each turned the same 24 rules from public protocol documents (Bitcoin, Zcash,
Ethereum) into Lean 4, separately and from the text alone. The question: when their versions differ, was a model
wrong, or was the text unclear?

AI agents wrote everything here, under human direction: the choice of rules, the reference, the answers, the
proofs, the checks and this text. Nothing here asks for trust in them. Every number below can be reproduced with
one command.

| What | Result |
|---|---|
| Answers | 72 (24 rules, 3 models), all compile |
| Agreement with a separate Python reference on 33,376 inputs | Opus 24 of 24 rules, Sonnet 21, Haiku 21 |
| Pairs of answers to the same rule | 72: 24 proved equal for every input, 10 separated by an input, 38 open |
| Rules with a difference | 5: 2 unclear texts, 2 model errors, 1 impossible input |
| Mistakes planted in correct answers, to test the comparison | 16 of 16 found |
| Separate task: proofs about such rules (Opus only) | 8 of 8 accepted, with Lean's standard axioms only |

[results/differences.md](results/differences.md) explains each of the five rules, with the evidence outside the
text where there is some. Two examples:

- **An unclear text.** ZIP 321 defines the names in a payment link by a grammar in which upper and lower case do
  not matter. By the letter, `Amount=5` is an amount. Zcash's own library reads it as an unknown parameter.
- **A model error.** One version of ZIP 203 never rejects an expired transaction. Comparing it with either other
  version shows that at once.

This pilot is too small to say how often each cause occurs.

## Run

```sh
./run.sh
```

It downloads the 22 source documents at pinned commits, checks their SHA-256, rebuilds the task files, and runs
all comparisons and proofs. It takes about a minute.

Needs `python3` (3.10 or later; run here with 3.13), `curl`, `sha256sum` and Lean 4.37.1
([install](https://lean-lang.org/install/)). If `lean` is not in the path: `LEAN=/path/to/lean ./run.sh`.

## How it was done

1. An AI agent cut the 24 passages out of the documents and wrote a fixed Lean signature and a description of the
   arguments for each (`rules.json`).
2. Each model got `TASK.md`, the 24 task files and the Lean compiler. No test data, no web, no other files. One run
   per model, on 23 December 2026, with Claude Opus, Sonnet and Haiku as offered in Claude Code on that day. The
   exact version numbers were not recorded.
3. The agent wrote the reference (`pilot/reference.py`) before it had seen any answer. All answers were then run on
   inputs around the edges of each rule and on random variations of them.
4. For each pair of answers without a difference, one fixed Lean tactic tried to prove them equal.
5. For the proofs, the agent wrote eight statements about such rules (`proofs/problems`), for example that the
   payouts of ZIP 208 never add up to more than 21 million ZEC. Opus proved them.

## What is in it

| File | What it is |
|---|---|
| `TASK.md`, `rules.json` | The instructions, and for each rule the signature and the description of the arguments |
| `answers/<model>/` | The 24 answers of each model and its notes on open readings, unchanged |
| `results/differences.md` | Every difference and its cause |
| `results/table.md`, `results/pairs.md`, `results/comparison.json` | Written by `run.sh` |
| `proofs/` | Eight statements and their proofs, with the instructions |
| `pilot/reference.py` | The 24 rules in Python |
| `pilot/inputs.py` | The inputs |
| `pilot/compare.py`, `pilot/pairs.py`, `pilot/proofs.py` | The three checks |
| `pilot/rule_texts.py`, `data-sources.txt` | Rebuild the task files from the source documents |
| `pilot/lean.py` | Runs Lean |

## Limits

- One vendor. All three models are Claude models, and so is the agent that wrote the reference. A mistake they
  share stays invisible here.
- The models know these protocols from training. Some notes mention Bitcoin Core, which was not part of the task,
  so an answer can come from memory instead of the text.
- One run per model, 24 short rules, one task each. Rules that span several documents were not tried.
- Agreement on inputs is not equality. For 38 pairs nothing more is known than that no input separated them.
- Two of the questions were not good enough, and both model errors happened on them: one excerpt left out the
  sentence that states the rule, and one signature had no argument for the chain. See `results/differences.md`.
- The labels "unclear text" and "model error" are the reading of the AI agents. No author of a rule text has
  confirmed them.

## The rule texts and their licences

The texts are not in this repository. `run.sh` downloads them into `cache/`, which git ignores, and refuses to run
if a hash differs. `data-sources.txt` lists every document with its commit and the licence it names. Most are in
the public domain or under BSD, MIT or CC0. BIP 34 and BIP 68 name no licence.

## Licence

Apache-2.0 for everything in this repository, see `LICENSE`.
