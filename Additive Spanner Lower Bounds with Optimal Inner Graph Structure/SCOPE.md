# Scope for arXiv 2404.18337v1

For each fixed real C>0, the family and the positive lower-bound constant may depend on C. The spanner exponent is 3/17 and the emulator exponent is 1/14.

* Theorem 4.1, pp. 8–9. Take integers r≥4 and a≥8r.
* Theorem 6.6, p. 17. Take positive integers c,h with r=16c³h and a≥8r.
* Lemmas 6.7 and A.1, pp. 17–18 and 31–32. Use positive integers m=q², ν=2^d, ν²=mf, dm³≤ν, A=400q³f and Cᵢ=16m.
* Theorem 6.9, p. 20. Use vertex count Θ(a³r⁵c^(−35/3)) and density Θ(c^(1/3)). The edge count has exponent −34/3 in c. These powers agree with the page 20 calculation and permit the cubic stripe choice on page 29.

## Theorems 4.1 and 6.6

Pages 8–9 say “For any a, r > 0 ∈ Z” and give |V|=Θ(a³r), |E|=Θ(a³r²), |Π|=Θ(a²r⁴). Page 17 says “For any a, r, c > 0 ∈ Z” and gives |V|=Θ(a³r), |E|=Θ(a³r²/c²), |Π|=Θ(a²r⁴/c⁵). Both require each path to be a unique shortest path of length at least a/(4r), at most two shared vertices between distinct paths, and coverage of every edge. These qualitative properties are retained.

For 4.1 the checked range is r≥4, a≥8r. For 6.6 it is c,h≥1, r=16c³h, a≥8r, all integral. If interpreted uniformly for all joint growth, |Π| cannot exceed |V|² by unique shortest paths. For r=a³ and fixed c the asserted ratio |Π|/|V|² grows as a². The divisible grid is an additional sufficient integrality choice. This argument does not rule out more general rounding regimes.

## Lemma 6.7 and its repetition A.1

Pages 17–18 and 31–32 say “For any a, c > 0 ∈ Z”. Write A,Cᵢ for those two inner parameters. The original targets are Θ(A²) vertices, Θ(A²Cᵢ) edges, Θ(√A Cᵢ^(11/4)) sources and sinks, Θ(A Cᵢ^(5/2)) critical pairs, Θ(A/Cᵢ^(3/2)) private edges per critical walk, Θ(A√Cᵢ) distance for every source and sink, and Θ(Cᵢ³) complete matched blocks of side Θ(√A/Cᵢ^(1/4)). The distance on every matched pair is at most the minimum over the block, hence equal to that minimum. Uniqueness is a separate claim A.9.

For the simultaneous bounds take positive integers m,d,ν,f with ν=2^d, ν²=mf, d m³≤ν. Use m=q², Cᵢ=16m, A=400q³f for integer input scales. Lean proves the integer estimates in m,d,ν,f and does not need q to construct the graph. The displayed change of variables is a paper-level conversion. For Cᵢ=A³ the printed edge count grows as A⁵ and exceeds the O(A⁴) unordered pairs. The precise divisibility conditions are sufficient, with no claim of necessity.

## Sufficiency for the two main proofs

Let B be a natural number strictly above the fixed real budget. For emulators take any arbitrarily large positive integer t, r=(285212672B+4)t², a=32tr and ψ=32t. Then r≥4, a≥32r. The order exceeds every prescribed threshold by taking t large and is at most a budget-dependent constant times t¹⁴. Error exceeds t.

For spanners choose the explicit witness s=1319141376B+128, m=2^s, c=4m³. Here s is even and m is square. Given any prescribed order threshold M choose u≥M+2056cm²+7s+4 and T=2^u. Set d=7s+4+u, ν=mc²T=2^d, f=mc⁴T², h=ν−1, r=16c³h, ψ=mc⁶T³, k=mc⁴T³ and a=8rk. Then d≤2T, 2m³≤mc², ν²=mf, a≥8r, 4r(k+1)≤a, and k is even. There are exactly c blocks of ν ports, fitting the h+1 letters in each closed stripe. Also Cᵢ=Θ(c^(1/3)), A=Θ(r²/c^(35/6)) and ψ=Θ(r³/c^(29/3)), agreeing with pp. 18–19. The order is between T and a budget-dependent constant times T¹⁷. Error exceeds T³. Neither headline exponent changes.

## Theorem 6.9 and consequences

Page 20 prints |V|=Θ(a³r⁵c^(−23/2)), |E|=Θ(c^(1/4)|V|), |Π|=Θ(a²r⁴/c⁵), plus a private portion of order A/Cᵢ^(3/2) at each inner traversal. Under the displayed integral hypotheses and balanced-segment fit, the checked size bounds give |V|=Θ(a³rmν⁴) and |E|=Θ(a³rm²ν⁴). Substituting ν=Θ(r/c³) and m=Θ(c^(1/3)) yields powers −35/3 and −34/3 and density Θ(c^(1/3)). These match the calculations on p. 20. The final lower estimate on p. 21 with c^(1/4) is weaker. The difference matters when the stripe parameter varies. Cubic growth in a desired density is sufficient for the 1/3 power. The display alone would suggest quartic growth. The actual Lean proof chooses a much larger stripe count depending on B and directly charges private grid edges on k internal visits. It makes no assertion that this choice is Θ(B³) uniformly in B. At a fixed budget, neither discrepancy changes the powers of T or the conclusion n³ < K δ¹⁷.

### Meaning of Theorem 6.9(2)

The approved reading of “contains” on page 20 asks for a designated subset at each traversal. Its f distinct unordered edges occur in that leg and on no other critical path. Since A/Cᵢ^(3/2)=25f/4, this realizes the requested scale. The supporting lemma about all matched pairs in the inner graph before product pruning still bounds the **total** between f and 257f. Its sibling paths need not survive in each copy.

To see why this distinction matters, use the spanner parameters above as budgets grow. Start at (1,1,1) on the left with both minimal letters x=y=r/2. After k pairs the point (1+kr/2,1+kr/2,1+kr²/2) fits the box, so the label survives the length filter. Its second step reaches an internal left copy at height 1+r²/2. No path starts there because starts have height at most r²/8. Every visitor has taken an even number of steps, each raising height by at least r²/4 from an initial height at least one. Thus exactly two steps occurred, both minimal, and both coordinates and the start are forced. Only one label visits this copy. Its entire inner leg is private, of length L satisfying L/f=1+256m²(1−1/ν). This ratio grows without bound. This explanatory example concerns a stronger uniform total-count reading and is separate from the Lean proof of the designated bound.

## Other changes from the printed proof

* Routine indexing corrections include the full [ν²] range in A.4(3), f grid edges between levels 0 and f, parent levels ending at d−1, and ψ−1 interior subdivision vertices.
* The literal congestion bound r/2 in 4.6 and the closed stripe size and gap in 6.1 and 6.3 fail. The archive explicitly uses the inclusive alphabet size and a corrected gap 7r/(16c). These are changed numerical claims. They are not verified verbatim.
* The expansion, coordinate and tree changes, private core accounting, and inspection of conflicting powers are part of the corrected argument. Claim 7.2 uses consecutive source times. The comparison for 7.7–7.19 uses whole crossings on an even internal reference segment. It treats a zigzag as two crossings and allows a final inner tail.

## Exact product conditions and the downstream choice

The page 20 statement begins “For any a, r, c > 0 ∈ Z”. The simultaneous estimates in Density.lean have the positive integral parameters above, c=4m³, h+1=ν, r=16c³h, a≥8r, m²ψ=ν³, dm³≤ν and 4r(k+1)≤a≤8rk. For the move comparison also take c≥128, k even and 8c³L≤ψ where L=256νm(ν−1)+f. For the main application take m≥1319141376B, 2T³<k and 32c²T³<ψ. These are sufficient conditions on this construction.

The vertex factor in the proof divided by the printed one is c^(−1/6). The ratio of the two density factors is c^(1/12). Page 29 explicitly sets its stripe parameter c₁=Θ(c³) for budget c. The calculated 1/3 permits that choice with a large enough constant. A density of order c₁^(1/4) alone would only give order c^(3/4), insufficient for this comparison uniformly in c. The formal proof avoids assuming that display and uses 2Bn≤|Π|kf directly. The powers.py script checks the exponent arithmetic with exact fractions. It does not prove the graph bounds.

For the extra numerical differences, 4.6 p. 12 prints r/2, while the inclusive alphabet bound is floor(r/2)+1. At (a,r)=(64,8), start (1,1,1) on the first side with x=4 and y=4,…,8 gives five paths of lengths 30,24,18,14,12 with the same first edge. For 6.1/6.3 p. 16 the printed cardinality is r/(16c³) and separation r/(2c). For (c,r)=(2,256) the closed interval has three values and minimum gap 62. The corrected general size and lower gap are h+1 and 7r/(16c). The length 30 example also contradicts the 2a/r upper estimate used on p. 15. These discrepancies concern intermediate estimates. They give no counterexample to either main bound.
