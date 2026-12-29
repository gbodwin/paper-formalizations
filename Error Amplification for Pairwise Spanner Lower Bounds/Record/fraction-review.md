# Independent mathematical review of B983–1011

I compared Release/Fraction.lean (SHA-256 `8ec13d4b272468781c92ae4db96376801bb073de64e8fa3f6c4236823af12ff3`) with the pinned text and the concrete hypotheses in TokenProof.build. This review applies only to the private supplement. I did no compilation or replay.

**Verdict.** The supplement proves the corrected intermediate fraction. Release.assigned and tolerance give the original implication under disjoint positive ownership with the layer coverage factor restored. For the actual balanced plan, Release.uniform chooses e = d/(18 L_(2k−1)) before the graph, plan, layer and H, for fixed balancing parameter h, depth k and real d > 0. It counts the requests with every required edge of that layer retained, so the complementary missing fraction is at least 1−d.

For a nonempty layer the two edge counts use only that layer. A complete token contributes b charges, each retained edge accepts at most 2 L_(2k−1) charges by the orientation bit and congestion, and the layer has at most 9 a u^k b edges. The last bound follows from Detail.edges_exact and base_size using the leaf graph bound 2m+u, ownedCount m ≤ 4uab, and positive a,b available in build. No new density assumption is needed there.

For repeated records the fraction counts tokens with multiplicity. For injective ordered record endpoints, TokenProof.distinct gives at least a u^k distinct unpadded requests. Each complete request has a complete representative, so the same fraction holds for that set. Injectivity is not guaranteed in the general construction. The supplement makes no unconditional fraction claim over merged or padded demands. The global missing-edge witness in the frozen proof requires no such claim.
