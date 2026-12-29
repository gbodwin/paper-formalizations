# Strategy-Stealing is Non-Constructive [Lean formalization]

Greg Bodwin and Ofer Grossman, [arXiv 1911.06907v1](https://arxiv.org/abs/1911.06907v1), 15 November 2019.

[The final theorems](base/TapeResults.lean) prove the two search reductions from the decision hardness assumptions credited in the paper. Each theorem fixes a deterministic single-tape query machine and a polynomial for each deterministic PSPACE language. On every input the query is valid, at least one permitted answer exists, and **every** permitted answer has the correct leading bit.

| Result | Construction and decoding | External input |
| --- | --- | --- |
| Theorem 1.5, `Steal.Single.theorem15` | Two copies of the free Hex cells and two tokens. Both players have the same circuit and the game is draw-free. Every optimal opening differs from the blue token exactly when Red can force a win moving next. This also yields the transfer for the general relabelled problem. | `Code.Reisch22` (Theorem 2.2), hardness for explicit partial positive square Hex boards with Red next |
| Theorem 1.8, `Steal.Single.theorem18` | Adjoin a new minimum. Every winning opening differs from it exactly when the first player can win the original game. Includes the empty source. | `Code.Grier27` (Theorem 2.7), hardness for explicit finite posets with downset deletion |

Both [source assumptions](base/StrategyStealing.lean) use deterministic polynomial-time table output with a bounded dimension. They are theorem arguments. [Hex crossing](base/CompleteHex.lean) is proved internally. The [compiler bound](base/Single-tape.md) is `T + 1 + C(T)(4C(T) + 10)` transitions through query generation, excluding the oracle and the final bit observation. The space upper bounds are separate polynomial-space solvers on typed promised inputs.

## Corrections and scope

* **Definition 1.3.** For strategy stealing, require a single permutation taking each player's winning family to the other's. Applying [`Family.Iso.forward`](base/Repair.lean) in both directions with that same permutation gives the two hand equivalences used by `Family.Iso.repaired`. This sufficient condition allows non-involutions. The printed one-way isomorphism remains available for the general search problem. [`Six.sharp`](base/Minimal.lean) proves that six cells are necessary and sufficient for a counterexample to the original no-Second-win inference, with a draw-free witness.
* **Page 2, footnote 1.** Require a decisive optimal-play outcome in the original game. [`Role.sharp`](supplement/RoleChoice.lean) proves that the chooser wins exactly when one original player can force a win. Drawn leaves may still exist. Neither this qualification nor the symmetry repair changes the two reductions.
* **Theorems 1.1 and 1.2.** Empty positive square Hex is a First win. A positive [poisoned Chomp rectangle](base/Poison.lean) is a First win exactly when it has at least two cells. See [Figure 4](supplement/Branches.lean) for the outcome split.
* **Other arguments.** [One-copy Hex](supplement/OneCopy.lean) explains why a single token answer can be ambiguous. The [short-certificate consequence](supplement/ShortWitness.lean) is conditional on a sound polynomial-time checker and short witnesses. It gives no unconditional complexity separation.

The [statement map](base/Statement-map.md), [scope register](base/Scope.md) and [supplementary ledger](supplement/Ledger.md) locate the proofs, hypotheses and corrections. Survey examples, cited literature, informal bounded-player predictions and open questions are outside the proof claim. The [source pin](base/Source-pin.json) identifies the labelled 422-line v1 extraction. No binary PDF hash is claimed.

## Reproduction

The two directories retain the reviewed source files, manifests and historical notes. The nested archive is regenerated from source. Run the following from this paper directory on Linux with Python 3.11 or later. The commands use a temporary copy and leave the checkout unchanged.

```sh
set -eu
tmp=$(mktemp -d)
cp -R base supplement "$tmp/"
cd "$tmp"
nested=StrategyStealing-1911.06907v1-SingleTape-Lean.zip
outer=StrategyStealing-1911.06907v1-SourceAudit-Lean.zip
(cd base && sha256sum -c MANIFEST.sha256)
python3 base/package.py "supplement/$nested"
(cd supplement && sha256sum -c MANIFEST.sha256)
python3 supplement/pack.py "$outer"
echo "a57503204f09a01c90e1d072e4f2fdc1d7b20f1fcde426955ced70265ba7db36  supplement/$nested" | sha256sum -c -
echo "ea0e747a21a4122d49727c169593ca56dd1c3e8677390e457e64ba9b0abd3dfb  $outer" | sha256sum -c -
```

In that same temporary directory with Lean 4.34.0 and leanchecker on PATH, run the offline verification commands below. These proofs use the Lean distribution alone.

```sh
(cd base && python3 verify.py)
(cd supplement && python3 review.py && python3 verify.py)
```

The [base transcript](base/verification.log) covers 58 modules and 3,223 project declarations, including fresh kernel replay of the full import closure. The [supplement transcript](supplement/transcript.log) covers four additional modules and 154 declarations with per-module replay against verified imports and fresh replay of RoleChoice. The audits allow only `propext`, `Classical.choice` and `Quot.sound`. The two transcripts are separate.
