# Weighted Additive Spanners [Lean formalization]

Reyan Ahmed, Greg Bodwin, Faryad Darabi Sahneh, Stephen Kobourov and Richard Spence. [arXiv 2002.07152v5](https://arxiv.org/pdf/2002.07152v5), 29 June 2021.

All twelve numbered theorem conclusions hold with the [proof corrections](CORRECTIONS.md). The [aggregate statement](previous/pairwise4/WeightedAdditive.lean) gives the seven distinct spanner bounds together, with explicit finite constants and a second walk-based interpretation of distance. The [main declarations](previous/pairwise4/WeightedAdditive/Statements.lean) include Theorems 1–4 and the equivalence with Definition 1.

The graph is finite and undirected. Each input edge has a positive real weight at most W. A spanner uses original weights and preserves each reachable demand within the stated additive error. Unreachable pairs impose no finite-distance requirement. Here n counts vertices, p counts ordered demand pairs and S is the source set.

| v5 | Additive error | Edge bound | Mathematical proof | Executable Lean guarantee |
|---|---:|---|---|---|
| 4, 6 · subset | 4W | O(n√\|S\|) | [All](previous/pairwise4/WeightedAdditive/All.lean) | [Subset](previous/pairwise4/SpannerExec/Edges.lean) |
| 1, 7 · pairwise | 2W | O(np¹ᐟ³) | [Paper](previous/pairwise4/WeightedAdditive/Paper.lean) | [PairTwo](previous/pairwise4/PairTwo/Output.lean) |
| 2, 8 · pairwise | 4W | O(np²ᐟ⁷) | [Paper](previous/pairwise4/WeightedAdditive/Paper.lean) | [PairFour](previous/pairwise4/PairFour/Output.lean) |
| 3, 9 · pairwise | 8W | O(np¹ᐟ⁴) | [Paper](previous/pairwise4/WeightedAdditive/Paper.lean) | [PairEight](previous/pairwise4/PairEight/Output.lean) |
| 10 · all pairs | 2W | O(n³ᐟ²) | [All](previous/pairwise4/WeightedAdditive/All.lean) | [AllTwo](previous/pairwise4/AllTwo/Output.lean) |
| 2, 11 · all pairs | 4W | O(n⁷ᐟ⁵ log n) | [Paper](previous/pairwise4/WeightedAdditive/Paper.lean) | [AllFour](previous/pairwise4/AllFour/Output.lean) |
| 3, 12 · all pairs | 8W | O(n⁴ᐟ³) | [All](previous/pairwise4/WeightedAdditive/All.lean) | [AllEight](previous/pairwise4/AllEight/Output.lean) |

[Theorem 5](previous/pairwise4/WeightedAdditive/Light.lean) gives at least dℓ/3 distinct neighbors of a shortest path missing ℓ edges after d-light initialization. The [majority proof](previous/pairwise4/WeightedAdditive/Majority.lean) uses Lemmas 2–4. Its [ordered count](Orientation.lean) identifies precisely the omitted edges. [Tightness](previous/Tightness.lean) treats the page 3 remark.

The typed executable results apply to finite simple undirected graphs on ordered vertices with positive rational weights. They certify edge selection, original weights, requested reachability and distance bounds. The randomized algorithms support finite tapes and deterministic completion. The [finite probability model](previous/pairwise4/WeightedAdditive/FiniteLaw.lean) assumes its stated independent laws. Entropy sources, parsing, machine runtime and equivalence to other implementations are outside the proofs.

## Reproduction

The three nested Lake packages retain their reviewed paths. Run the following from this paper directory with Lean 4.34.0, Git and the pinned mathlib dependencies. The repository root configuration is independent. Each package has its own build directory.

```sh
set -eu
sha256sum --quiet -c SHA256SUMS
for dir in previous/pairwise4 previous .; do
  ( cd "$dir"
    lake exe cache get
    lake build
    for audit in scripts/Audit*.lean Audit*.lean; do
      if test -f "$audit"; then
        lake env lean -DautoImplicit=false -DwarningAsError=true "$audit"
      fi
    done
  )
done
( cd previous/pairwise4
  for target in SpannerExec AllTwo AllEight PairTwo PairEight AllFour PairFour; do
    lake env leanchecker -v --fresh "$target"
  done
)
( cd previous && lake env leanchecker -v --fresh Tightness )
lake env leanchecker -v --fresh Orientation
```

See [verification and scope](VERIFICATION.md) for the recorded audits. The command-line entry points each define their own main and should be run separately.
