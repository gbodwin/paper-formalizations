# Four compact LPs for the corrected test

**Scope.** Fix n ≥ 1 and an explicitly listed table of k+1 affine rational rows per agent. Utility is the minimum of the rows. The reference a is rational in the closed unit cube. Require strictly positive cross slopes on every piece and utility range in [0,1] on the whole cube. These are the same sufficient representation conditions as in [BATCH.md](BATCH.md). All deviations quantified in the conclusion are real. The corrected controller uses the replacement for Program 4. This extension to Theorems 3 and 17 leaves the finite value-query obstruction intact.

**Result.** Given exact primal and dual basic solutions, Lean proves that the four kinds of requests have polynomial size, checks their replies, and proves the resulting decision agrees with the full real core definition. The bound after validation is 3n+2 requests. The separate polynomial-time conclusion below uses standard external rational LP results and ordinary bit algorithms. Lean formalizes the reduction, sizes and checker charges. It contains no axiom of solver correctness or speed.

## LP and certificate

All new Lean names are under `PublicGoods.Exact.Bits`. A `Job d` lists m rows (αᵢ, Bᵢ, Aᵢ). Maximize z unrestricted in sign subject to

    0 ≤ xⱼ ≤ 1                      j = 1,...,d
    αᵢ z ≤ Bᵢ + Σⱼ Aᵢⱼ xⱼ          i = 1,...,m.

Rows with α=1 bound the objective. Rows with α=0 constrain x. A rational `Ticket` contains x, z, row multipliers w and upper-bound multipliers u. In addition to the primal inequalities, `Verify` checks

    w,u ≥ 0       Σᵢ wᵢ αᵢ = 1       Σᵢ wᵢ Aᵢⱼ ≤ uⱼ
    Σᵢ wᵢ Bᵢ + Σⱼ uⱼ ≤ z.

Multiplying the row constraints at any feasible real pair by w, then using 0 ≤ x ≤ 1, bounds its objective by the displayed dual cost. The rational pair attains the bound. See `optimal` in CompactLP.lean, `shortCheck_sound` and `Independent.lp_check`. No strict inequality is passed to a solver. The controller tests the exact signs of attained optima.

Under the standard provider hypothesis, every submitted job is `Legal` in the proved controller run. An unchecked adversarial reply can produce an illegal follow-up job before verification finishes. A feasible point exists and at least one unit row gives a finite upper bound. Floor, price and range have only unit rows. Gain permits zero actions with suitably low z. Residual permits keeping the current vector with no reductions. Degeneracy, ties, a zero cap and a zero diagonal price require no perturbations. Thus infeasibility certificates are unnecessary here. This checker offers no verdict for an arbitrary infeasible LP.

## The four requests

The row bounds use the original n, including inactive coordinates. Let s be the current number of active agents.

| Request | d | m | Construction and meaning |
|---|---:|---:|---|
| Floor | n | n | Constant rows uᵢ(a)−uᵢ(0). The box coordinates are unused. |
| Gain | n | s(k+1)+n | Every active piece shifted by −uᵢ(a), then one hard cap per coordinate. Use cap 1 for the grand test and a thereafter. Force outsiders to zero. |
| Price | n² | s(k+1)+s(s−1) for distinct IDs | Each active diagonal row evaluates one utility piece on an independent action row Yᵢⱼ=xⱼtᵢⱼ and subtracts uᵢ(x). Each ordered off-diagonal row gives Yⱼⱼ−Yᵢⱼ. All rows are unit rows. |
| Residual | n | 1+3s+n | One unit row −Σⱼyⱼ. For each active i enforce yᵢ≤xᵢ, equality when Wᵢᵢ=0, and the flow inequality below. Mask outsiders with n hard caps. |

Price uses x from the checked gain reply and t in the unit cube. Scaling covers all Y in the required boxes even if xⱼ=0. Sum the dual wᵢ over rows carrying each ordered tag to obtain W. The weighted diagonal and off-diagonal sum bounds all real arrays. The previous gain optimality rules out a positive common margin. Thus `price_reply` produces the required multiplier. No comparison of numerical derivatives or extra optimization is needed.

For the residual put v=x−y. Require vᵢΣⱼWⱼᵢ ≤ ΣⱼWᵢⱼvⱼ over active j. The soft row minimizes total remaining mass, equivalent to maximizing the sum of reductions. The response is (−z,y). The mask for the next round consists of the positive remaining coordinates. See `gain_reply`, `grand_reply`, `floor_reply`, `price_reply`, `pack_reply` and the earlier progress proof.

## Explicit bit budgets

Use `Small b q` for reduced fractions with absolute numerator and positive denominator at most 2^b, inclusive. Choose b by scanning all input fields, including a. The dense table and reference have n(k+1)(n+1)+n rational fields, so n, k and the required b are bounded by actual input length. An artificially enormous binary width hint need not be honored. Encode a bounded fraction with a sign and two (b+1)-bit magnitudes, padding with zeroes. This is a sufficient layout. Lean checks heights, field counts through the budget formulas and the charged volume. There is no verified bitstream parser.

For row width c put

    R = m + 2d + 2
    W(R,c) = R² + (c+2cR²)R
    T(d,m,c) = 2 W(R,c) + 1
    J(d,m,c) = d+m+c+3 + m(d+2)(2c+3)
    H(d,m,c) = (m+2d+1)(2 T(d,m,c)+3)
    B(d,m,c) = J(d,m,c) + H(d,m,c).

J uses three unary header fields with terminators. H uses the known request dimensions and bound. These are upper bounds for padded messages. They can greatly exceed actual compact encodings. The `volume` meter charges B at the actual row count and the indicated width. It never constructs the padding.

The solver hypothesis `Standard f` gives `Verify` and, for each field, a difference of two determinant ratios of order at most R with entries of width c. It need only hold on legal jobs. In DetWidth.lean the proof of `basic_width` clears the denominators of both matrices with a single product of size at most 2^(2cR²). The determinant expansion has at most 2^(R²) terms. Reduction of the ratio yields width W, and subtraction yields T. This proof does not enumerate determinants to check replies. `standard_checked` proves that a standard reply passes the executable size and optimality tests. The checker accepts any sufficiently short optimal pair.

Here are polynomial substitutions for all four jobs. Multiplication is ordinary integer multiplication.

    E(t) = b + n(b+t+1) + 1
    F = 2E(b)+1                       G = b+E(b)+1
    M = n(k+1)+n                      X = T(n,M,G)
    P = n(k+1)+n²                     C = b+E(X)+1+b+X+X+1
    U = P(T(n²,P,C)+1)                A = U+n(U+1)+1
    Q = 1+4n                          D = X+A+n(A+X+1)

| Job | Request bits ≤ | Reply bits ≤ | Main bound |
|---|---|---|---|
| Floor | J(n,n,F) | H(n,n,F) | `start_cost` |
| Gain | J(n,M,G) | H(n,M,G) | `gain_cost` |
| Price | J(n²,P,C) | H(n²,P,C) | `price_cost` |
| Residual | J(n,Q,D) | H(n,Q,D) | `pack_cost` |
| Optional range check per agent | J(n,k+1,b+1) | H(n,k+1,b+1) | `range_cost` |

Here E bounds a payoff, X a returned gain coordinate, U a decoded price, and A a flow coefficient. Widths stop growing at the end of **each** round. Only the mask passes into the next solve, with the original table, reference and caps. In particular the proof never composes a degree-increasing polynomial n times. By `reduction`, `Budgeted.reply` and `communication`, the total charged exchange after validation is at most

    B(n,n,F) + B(n,M,G) + n [B(n,M,G) + B(n²,P,C) + B(n,Q,D)].

Optional validation checks the reference, cross slopes and individual piece minima on the cube, plus at most n LPs for the upper range bound. Each such LP maximizes the lower envelope minus one. Their additional budget is n B(n,k+1,b+1). `validate_iff` and `complete_spec` check the mathematical result. The validation calls are outside the formal controller meter. The separate bound of n follows by inspecting the single range job under the agent quantifier in `validate`. It counts logical requests and carries no compiled invocation count guarantee.

## Checker cost and execution boundary

`Work.measured` is executable. `measured_check` proves its decision equals `shortCheck`, and `measured_cost` and `work_bound` prove its charge is

    (m+2d+1) + 2d + m(2d+3) + m + d + (2m+1) + d(2m+1) + (2m+d+2)
    = 4md + 9m + 7d + 4 ≤ 12(m+1)(d+1).

Charge one for a rational addition, multiplication, comparison or field size test. A sum starts at zero. There is no charge here for Boolean plumbing, indexing, allocation or the meter itself. This is a mathematical accounting model. The equivalent ordinary checker can short-circuit. `bitTest_iff` justifies the executable logarithmic threshold predicate without constructing enormous powers.

For h=T(d,m,c) and L(s)=s(c+h+1), `Work.partial_primal` and `Work.partial_dual` bound the left primal product by width c+h, the partial affine values by c+L(d)+1, both partial dual dot products by L(m), and the partial dual cost by L(m)+d(h+1)+1. They apply to arbitrary subsets. With bounded messages, even unreduced cross products in one arithmetic operation have polynomial length. Binary integer arithmetic, division with remainder, gcd normalization and comparison thus suffice in polynomial bit time.

For an untrusted supplier **use only a returned record with verified=true**. The theorem `accepted` shows soundness without any behavior or height assumption on the provider. It covers both Boolean outcomes. A failed check gives no conclusion. The current Lean meter aggregates verification flags and can use a reply before the aggregate is inspected. For adversarial streams a bounded front end should enforce the field lengths and check each ticket before proceeding. There is no runtime claim for an arbitrary function supplied as a provider.

## External algorithm and polynomial-time implication

The external algorithm assumed for the bit-time implication is the exact rational ellipsoid method for explicitly listed rational linear programs, with exact recovery of a rational optimum. A standard reference for polynomial-time rational LP is A. Schrijver, *Theory of Linear and Integer Programming* (1986), Chapters 13–14 (ellipsoid method and linear programming). Use ordinary LP strong duality for feasible finite optima. This paragraph states additional mathematical inputs, separate from the paper's external Lindahl identification [15]. None is introduced as a Lean axiom.

One call requests an optimal primal-dual pair. To implement the call by a single LP, impose both systems above and equality of their objectives and solve the resulting rational feasibility problem with zero objective. Its dimensions and listing size are polynomial in J. Strong duality gives feasibility. To obtain the `Standard` guarantee, separately reduce the supports of the two optimal solutions in their **original** standard-form systems. In the primal split z into a difference of nonnegative variables, put a slack on each row and each upper bound, giving m+d equations in m+2d+2 variables. The dual has m+d nonnegative variables, one normalization equation and d inequalities, hence m+2d variables after adding slacks. All coefficients and right sides still have width c.

If columns in a positive support are dependent, use rational elimination to find a nonzero integer dependence on that support. Both signs allow a sufficiently small step, so the objective derivative vanishes by optimality. Orient the dependence to decrease at least one entry and take the first step to a zero. Repeat at most R times per system. For bit control clear the input denominators once by their product. An independent set plus one dependent column gives an integer dependence via minors of this fixed integer matrix. These minors have polynomial bit length by the determinant expansion and can be computed by fraction-free elimination. For a vector with common denominator q, a step hitting coordinate i divides the step length by the nonzero integer direction component at i. A common denominator afterward is q times its absolute value. The numerator update is a difference of two products by direction components. Each step adds at most their polynomial bit bound plus one to the maximum numerator or denominator width. The initial exact ellipsoid output has polynomial length, so the conversion stays polynomial. At termination take independent rows of the original rational systems and apply Cramer's rule on the independent columns. Zero is a ratio 0/1 of order one. This gives precisely the determinant representation required for all coordinates including the difference representing z. Degeneracy is allowed.

Finally use arrays for the input and replies. Computing the n payoffs at a given point scans n(k+1) rows with n terms each. Construct the tables by the loops in the four jobs. Each entry takes a bounded number of scans of input rows, agent lists or tagged constraints. For example the matrix decoder sums at most P terms for each of n² entries. Column sums and flow rows require at most cubic arithmetic in n with the matrix materialized. Partial sums follow the same product and sum bounds as the coefficient proofs. Updating a mask scans n components. All loop depths inside one round are fixed, all loop limits polynomial, and the displayed formulas bound the binary sizes. There are at most n rounds. With the stated rational LP algorithm and usual bit operations this gives a polynomial-time reduction for the listed representation. The machine implementation and external solver theorem lie outside Lean’s proofs of correspondence and sizes. No speed conclusion follows for Fourier–Motzkin elimination, arbitrary real utilities, or the original deletion rule.

## Reproduction and independent checks

After building, run `lake env lean -DwarningAsError=true --run checks/RunLP.lean`. Handwritten tickets cover the four request types, validation, a two-agent array and a balanced residual. The test corrupts objectives, zeros multipliers, alters a residual dual cost and checks the exact numerator and denominator boundaries. It exercises both verdicts. The examples are specific suppliers without a global solver guarantee. `record/charge_check.py` separately computes the expected budgets from integer formulas. In checks/Fidelity.lean, `Independent.lp_check`, `any_supplier` and `bounded_controller` use coordinate inequalities, real feasibility and explicit finite coalitions.
