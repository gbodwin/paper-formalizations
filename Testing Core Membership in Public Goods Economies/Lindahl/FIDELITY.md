# Lindahl prices and the two boundaries

**Review of Greg Bodwin, [Testing Core Membership in Public Goods Economies, arXiv:1705.01570v1](https://arxiv.org/pdf/1705.01570v1).** The correction concerns the scope of the restatement in §3.3. The independently reviewed Lean supplement specifies a market because v1 does not formally define one.

## What the text actually says

> The Lindahl equilibria of a public goods economy with a differentiable utility function are precisely the outcomes a for which dₐu(a) = 0.

This is Theorem 15 ([15]), p. 9, L529–530, with the subscript typeset. The following checks matter for its quantifiers.

- Section 2.2, L240–269, allows all real actions in [0,1], continuous componentwise concave utilities in [0,1], and strict positive spillovers when other efforts increase with own effort fixed. It imposes neither strict own costs nor strictly positive partial derivatives at a cap.
- Section 3.2, L470–479, defines the limit of (u(a + tv) − u(a))/t as t decreases to zero and warns that boundary conditions may exclude directions. The direction v = a at zero is feasible and yields a constant zero quotient. If any aᵢ = 1, the ray is outside the cube for every t > 0. Lemma 12 explicitly assumes interiority only for its own statement. No preceding assumption removes zero or the caps from Theorem 15. Even an implicit restriction to defined directional derivatives leaves zero.
- Footnote 2, L135–137, refers elsewhere for a market definition. L110–111 places Lindahl equilibria in the core. L534–540 explicitly takes Theorem 15 as a black box. Footnote 4, L718–727, and Appendix B.1, L1151–1164, discuss an unbounded domain despite §2.2. Neither adds restrictions to §3.3. The zero example also works on the orthant.
- Reference [15], L862–863, is the two-page EC 2013 item by Elliott and Golub, [DOI 10.1145/2482540.2482556](https://doi.org/10.1145/2482540.2482556). Only its [bibliographic record](https://authors.library.caltech.edu/records/3bn3s-e1e64) was checked. No claim about the exact wording of that item follows.

The separate [12 September 2013 working paper by Elliott and Golub](https://economics.yale.edu/sites/default/files/golub-130918.pdf) is the source for the market. Definition 6 requires one real matrix P. For every i the candidate a must be affordable, and uᵢ(x) ≤ uᵢ(a) must hold for **every** affordable x on the domain. Affordability is

    qᵢ(x) = Σ_{j≠i} Pᵢⱼ xⱼ − xᵢ Σ_{j≠i} Pⱼᵢ ≤ 0.

Income uses xᵢ, including when x differs from a. No sign restriction is added. Summing qᵢ gives zero at every x, so all qᵢ(a) vanish. The column-clearing form in Definition 12 follows by completing the diagonal. The original domain there is the nonnegative orthant. Applying the same formula only to cube purchases is an explicit adaptation.

Working-paper §§2.1–2.2 have real-valued continuously differentiable concave utilities, strictly negative own derivatives, weakly positive cross derivatives, connected benefits and bounded opportunities for strict proportional improvement. Its Theorem 2 is **explicitly nonzero**. Remark 4 and Proposition 8 address zero separately through Pareto efficiency. Neither example below contradicts the working-paper theorem.

## One economy isolates both issues

For two agents, with j the other agent, let Uᵢ(x) = (3 + 4xⱼ − xᵢ − xᵢ²)/7. This smooth concave polynomial has cube range in [1/7,1], own slope −(1+2xᵢ)/7 and cross slope 4/7. On the orthant, if scaling by s > 1 strictly improves both agents, the largest effort m satisfies 3m > (s+1)m², giving m < 3/2.

**Zero gives a false positive.** At a = (0,0) the radial derivative is zero. The grand coalition can play (1,1) and raise both utilities from 3/7 to 5/7. At least one agent can afford this profile at any prices because expenditures sum to zero. Thus zero is neither supported nor in the core. This directly refutes unrestricted sufficiency under the specified market, and conflicts with combining the unrestricted criterion with v1’s own Lindahl-implies-core assertion even without choosing prices.

**The cap first raises a definition problem.** At a = (1,1), the v1 forward derivative has no feasible positive steps. If one instead uses a smooth ambient derivative, each radial component is 1/7. Reciprocal unit taxes give xⱼ ≤ xᵢ and hence Uᵢ(x) ≤ (3 + 3xᵢ − xᵢ²)/7 ≤ 5/7 on the cube, with equality at a. This refutes necessity for the ambient interpretation on the cube. On the orthant any prices making a affordable make (3/2,3/2) affordable by homogeneity, with utility 3/4 > 5/7. The cap example relies on restricting purchases.

## A domain repair and its proof

For a nonempty finite v1 economy, define Lindahl support using the cube budget above. Suppose a is feasible, **a ≠ 0 and every aᵢ < 1**, and each component has an ambient derivative at a. Then support is equivalent to dₐu(a) = 0. This is a minimal uniform edit in the sense that neither exclusion can simply be dropped for the same test. Individual zero coordinates are allowed. There is no claim that every boundary point violates the equivalence.

Scaling both ways is feasible locally and preserves affordability, so support forces zero slopes. Conversely, if some aᵢ = 0 then scaling the other efforts up strictly benefits i. Concavity bounds this secant gain by the derivative, contradicting zero slopes. Thus a is interior. A direction improving every derivative would contradict the maximal coordinate ratio to a and the positive cross effects. Separation supplies nonnegative welfare weights annihilating the derivative image. The positive cross effects force every weight to be positive. The weighted gradients clear and support a by concavity. This proof needs no equilibrium identification axiom. If an orthant-concave extension agreeing on the cube is supplied, any strictly better affordable purchase yields one on a short segment inside the cube below the upper caps. This extra premise is only for comparing the domains.

## Effect on the other claims

Theorems 2 and 16 use informal “local information.” Here the certificate means core membership in the economy and in every admissible globally ambient-differentiable economy with the same utility levels and first derivatives at a. With global ambient differentiability of the tested economy, support implies this certificate throughout the cube. The converse holds on the repaired domain. In the strict interior the tested economy needs derivatives only at a. Zero by itself does not refute the certification claim.

**The converse fails at the upper corner under this reading.** For agents 1, 2, 3 let a = (1,1,1) and

    B = [−1  1  0]
        [ 1 −1  0]
        [ 1  1 −2]
    uᵢ(x) = 1/2 + ((Bx)ᵢ − (1−x₃)²)/8.

This is smooth, cube-valued and concave. The term −(1−x₃)² increases strictly up to 1 even though its derivative vanishes there. Spillovers are strict in levels. The working paper's marginal assumptions need not hold, including the third own slope −x₃/4 at zero. At a the derivative is B/8 and Ba = 0. In every matching economy the concavity bound on gain at x is (Bx)ᵢ/8. If agents 1 and 2 both join, their bounds sum to zero. If only one joins, that agent's bound is nonpositive since the other plays zero. Agent 3 alone has bound −x₃/4. No coalition can block.

For a supporting market any feasible y with (B(y−a))ᵢ > 0 must satisfy qᵢ(y) > 0, since otherwise the affordable segment from a gives a strict improvement. At y = (1,1,0) this forces q₃(y) > 0. For i = 1,2 reduce coordinate i of y slightly to get a positive tangent gain for i, hence qᵢ(y) ≥ 0 by continuity. This contradicts balance. The argument uses tangent gains along segments, without requiring either of the first two agents to prefer y itself.

Theorems 1/9 and 3/17 do not depend on the Lindahl identification. Their separate caveats and the reviewed v7 results remain unchanged. The older theorem with an abstract market predicate stays conditional. The new concrete theorem concerns exactly the stated budget and domain.

## Audit trail

A second AI mathematical reviewer with a separate context checked v1, the independent working-paper source, assumptions, examples and proof scope. This was a mathematical review, separate from kernel replay. The labeled v1 extraction matched SHA-256 `13572af3cf3ddf8f8b14afeedd1cdb7bf7c5be0f49e525d8d96d14f3f9fae6e7`. The working-paper reader returned different pagination and line formatting to the reviewer. Both passage records are retained in reference.json and reference-review.json. Neither is a PDF binary digest.
