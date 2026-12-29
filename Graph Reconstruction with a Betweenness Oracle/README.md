# Graph Reconstruction with a Betweenness Oracle

Lean 4 formalization of the [STACS 2016 article](https://doi.org/10.4230/LIPIcs.STACS.2016.5) by Mikkel Abrahamsen, Greg Bodwin, Eva Rotenberg and Morten Stöckel.

The main results reconstruct finite simple undirected **unweighted** graphs. A query asks whether a given vertex lies on some shortest path between two specified vertices. The program is chosen before the hidden graph and can observe it only through queries. Costs count oracle calls. The proofs allow unrestricted offline computation.

| Result | Input and guarantee | Lean entry point |
| --- | --- | --- |
| Theorem 9 | Every graph, deterministic reconstruction in at most 4n² queries | [Oracle.theorem9](Oracle/General.lean) |
| Theorem 21 | Connected graphs, Õ(n³ᐟ² D⁴) queries | [Oracle.bounded](Oracle/Rates.lean) |
| Theorem 28 | Connected graphs with unique shortest paths, Õ(n D²) queries | [Oracle.unique_paths](Oracle/Rates.lean) |
| Weighted remark after Lemma 16 | One rooted shortest-path tree on X with strictly positive symmetric edge lengths, Õ(\|X\| D²) queries | [Oracle.Weighted.weighted16](Oracle/WeightedTree.lean) |

For Theorems 21 and 28, n is the vertex count and D is a supplied positive degree bound at most n+1. The query cap holds on every run. For each fixed positive integer c, the failure probability is at most (n+1)⁻ᶜ. The geodetic result strengthens the paper's cubic degree dependence to quadratic. The [unknown-degree variants](Oracle/Adaptive.lean) give zero error and a high-probability query cap.

In the weighted result, X contains its known center, each member is reachable from the center, and X contains all shortest paths from the center to each member. Ties are allowed. The algorithm learns immediate ancestors and returns the parent edges of one tree. It does not recover all edges or their weights. The [zero-length counterexample](Oracle/ZeroWeight.lean) shows why positivity matters.

## Scope and review

The [crosswalk](docs/CROSSWALK.md) links all 33 numbered items to their definitions and statements. The [mathematical review](docs/REVIEW.md) gives the exact finite bounds and explains corrections to the printed argument. In particular, the splitter uses threshold tests, Claim 18 excludes the root, Claim 26 needs a parameter range for its simplified bound, and Claim 30 allows the incoming parent edge. The main bounds survive these changes.

The original independent AI reviews cover the [initial proofs and supplements](docs/fidelity-blind.md), [second assessment](docs/fidelity-primary.md), [unknown degree](docs/fidelity-adaptive.md) and [weighted extension](docs/fidelity-weighted.md). Their historical labels describe the versions reviewed.

## Run the checks

Use the Lean 4.34.0 toolchain and the locked dependencies in this directory. Run the following commands from this paper's directory. The repository's root workflow covers other libraries. The [paper-specific transcript](evidence/release-strict.log) records a clean build, recursive audit of 1,353 declarations and kernel replay of all 45 project modules including the import root.

```sh
sha256sum -c SHA256SUMS
sha256sum -c evidence/modules.sha256
lake exe cache get $(grep -h '^import Mathlib' Oracle/*.lean | cut -d' ' -f2 | sort -u)
bash scripts/verify.sh
python3 examples/reconstruct.py
```

The audit rejects placeholders, unsafe declarations and axiom dependencies beyond propext, Classical.choice and Quot.sound. Each proof module is replayed separately. The last invocation checks the complete Oracle namespace again. The [Python examples](examples/reconstruct.py) are separate illustrations.

## Provenance

The [source pin](docs/SOURCE.md) identifies the conference version and the reader extraction. Its digest is for the extracted text only. The reviewed revision 4 ZIP has SHA-256 `a84ac957b2342164bebe96d396641673d43912432fa8f1462585507ce162bb6e`.

All proof and audit sources, scripts, dependency pins and review reports match that archive byte for byte. This directory replaces the original README, omits a personal storage receipt and adds the release transcript. The [historical checksum list](evidence/reviewed-archive.sha256) refers to the original ZIP contents. Use [SHA256SUMS](SHA256SUMS) for this public directory.
