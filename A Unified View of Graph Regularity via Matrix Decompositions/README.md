# A Unified View of Graph Regularity via Matrix Decompositions

[Paper, v5](https://arxiv.org/abs/1911.11868v5) · [All 29 claim groups and qualifications](source-map.csv) · [Lean sources](src/)

## Where to start

| Result | Mathematical argument | Constructive result |
|---|---|---|
| Theorems 1–4 | [Matrix approximation](src/GraphRegularity/Core.lean#L78), [partition bounds](src/GraphRegularity/Bounds.lean#L69) | [Weak and strong schedules](src/CalibrationLiteral.lean#L43) |
| Signed Lemma 10 | [Symmetric expansion](src/Calibration.lean#L80) | [Both half-weight streams and numeric residual](src/SymEndpoint.lean#L21) |
| Theorems 11–12 | [Calibration](src/CalibrationLiteral.lean) | [Weak](src/PartEndpoint.lean#L9) and [strong](src/PartEndpoint.lean#L27) refinement |
| Theorem 5 and Theorems 13–15 | [Finite p](src/T13.lean#L164), [occupied cells](src/Occupied.lean#L38), [weighted core](src/GraphRegularity/Core.lean#L33), [spectral tails](src/GraphRegularity/Threshold.lean#L36) | [Exact hypotheses](source-map.csv) |
| Theorem 16 and Corollaries 6 and 17 | [Supplied model](src/LinkSixteen.lean#L10) | [Loopless graphs](src/LinkLoopless.lean#L9), [optional loops](src/PartLoops.lean#L10) |
| Theorems 18–19 | [Tensor approximation](src/Calibration.lean#L12), [normalized selection](src/RationalSelector.lean#L122) | [Nonnegative exact selector](src/PartNineteen.lean#L5) |

The original single-diagonal greedy definition is unchanged. The constructive algorithm uses a separate positive vector and ordered signed rectangles. Theorem 16 assumes cut residual at most ε|E|/4 and retains exact bisection cardinality and three additive ε|E| guarantees. Theorem 19 restricts exact computation to nonnegative inputs, with polynomial dependence on the numerical sum of the costs. Approximation is unchanged.

The executable results charge data movement, arithmetic and control on formatted inputs. They assume a signed rectangle service, a real vector inequality or a bounded rational LP service where specified. See the [solver contracts and original verification notes](checks/original-readme.txt).

## Verify

Use the repository pins for Lean 4.34.0 and mathlib `5ed2965256430c3649e86755f9576b54eca72435`. With the dependency cache prepared, run from the repository root.

```sh
paper='A Unified View of Graph Regularity via Matrix Decompositions'
python3 "$paper/verify.py" --inventory
lake env python3 "$paper/verify.py" --jobs 3
```

The [wrapper](verify.py) reconstructs the two checksum tables and checks all 818 original file contents against the reviewed SHA-256 digests. To inspect that layout, run `python3 "$paper/verify.py" --restore new-directory`. The full command uses the [original driver](checks/verify.py) for a strict build of 808 modules, a recursive axiom check, joint kernel replay and smoke tests. Compiler-generated partial recursors are excluded from kernel replay.
