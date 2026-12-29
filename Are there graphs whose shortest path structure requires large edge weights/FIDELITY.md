# Independent fidelity review

The independent mathematical reader was a separate Codex agent who did not author the proof modules. This is a summary of that reader's signed-by-role reports, with a separate clean build by the authoring agent. It does not claim human certification or use of a second proof assistant.

## Scope and outcome

The reader reproduced the v4 text from the pinned PDF, checked the Figure 1 drawing and all 41 added source ranges, verified the 145 earlier declaration references and inspected the eleven additional modules and their audit driver. The six numbered theorems and eleven lemmas match their earlier sources. The reader found no defect in the statements as scoped. The additions do not enter any numbered result.

For the new separation the reviewer independently enumerated 21,960 simple paths over 756 reachable ordered pairs for N from 0 to 6 using reflected labels. There were 63 pairs with ties under H and 105 with strict inclusion of optimal sets. All H optima were G optima. The executable check in this directory separately uses the alternating orientations of the PDF and compares predecessor sets over 64,467 reachable pairs.

The reader verified that Cert.transfer controls every tight route, that the linear preserver and exponential full-system obstruction concern the same G, and that changing the support on the same labelled set costs at most the additional n+1 factor in the reduction. Polynomial comparisons fix the positive coefficient and degree. The arbitrary tie selection theorem supplies no aspect bound.

## Follow-up reading

The original three-vertex example separates the tie models with a unique G optimum at the critical pair. The reader asked about the literal case in which G already has multiple optima. The additional theorem Fig.tiedDiamond uses the support of Figure 1 with different weights. Both original two-edge optima survive, yet an invalid one-edge route joins them when its cost decreases from 3 to 2.

The initial large-crossing comparison concerned one red and one blue route. The follow-up theorem Cycles.Undirected.largeApprox proves the full approximate-path predicate. For each N and a > 1 a uniform threshold for all adjacent levels is max(3t₀, t₀/(a−1)) in the scaled convention. The proof charges every route crossing a level cut at least the additional crossing price. It proves that blue is shortest, red is strictly longer and red is a-approximate. The threshold need not be optimal. The reader inspected the additional file and confirmed that both precision questions were resolved.

## Identity of reviewed files

The hashes below use GNU sha256sum output lines with relative paths in C filename order.

* The eleven proof modules from Certificates through Systems, excluding Clarifications and audit drivers, have aggregate SHA-256 `b22eb4bdb15aa82d3dead1137ab21a1cbfa0b39cd9bab5913485bdc75f133da5`.
* Including ExtensionAudit gives `ba7310ccf0ebf115626676e245099b097580e85b17423bdb31e5472262f18d5f`.
* Clarifications.lean has file SHA-256 `90967dcb0e5a905b80054062ef724892b21ef4fdd7a7313ac7a180623efd80e6`.
* CP5-SOURCES.sha256 pins the original and supplemental modules before the two follow-ups. SOURCE.sha256 pins the final replay inputs, including Clarifications and ReleaseAudit. The three new references in the extended map bring the combined total to 148.

The independent reader reviewed mathematics and source fidelity. The build, audit and replay are separate evidence. The reader's review was read-only.
