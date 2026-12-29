import Representation
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Cost
open Algorithmic Algorithmic.Quad Learn

variable {V : Type} [Fintype V] [Nonempty V]
variable {A : Mat V} {τ : ℝ} {Q : Mat V → Cut V} {κ b : ℕ}

def pivotTemp (n b c d : ℕ) :=
  d + (polar n b c d + (2+bilinear n b c d) + d) + 1

omit [Nonempty V] in
theorem projectBits {M : Mat V} {u : V → ℝ} {x y : X V} {c d : ℕ}
    (hm : ∀ p, Bits b (M p)) (hu : ∀ i, Bits c (u i))
    (hx : ∀ i, Bits d (x i)) (hy : ∀ i, Bits d (y i)) (i : Bool × V) :
    Bits (pivotTemp (Fintype.card V) b c d) ((form M u).project x y i) := by
  have h : Bits 2 2 := by exact_mod_cast Bits.nat (le_refl 2)
  exact (hy i).add ((((polarSize hm hu hx hy).neg).div (h.mul (pairSize hm hu hx hx))).mul (hx i))

def centerBits (n t k : ℕ) := n*(playSize n t k+k+1)

theorem centerSize {f : (V → ℝ) → V → ℝ} {k : ℕ} (hf : Rewards f k) (t : ℕ) :
    let z := play (Learn.run f t)
    Bits (centerBits (Fintype.card V) t k) (ev z (f z)) ∧ ⌈ev z (f z)⌉₊ ≤ k := by
  intro z
  have hz : Prob z := play_prob (run_nn _ _)
  have u (i : V) : Bits k (f z i) ∧ 0 ≤ f z i ∧ f z i ≤ k := by
    obtain ⟨a,ha,h⟩ := hf z hz i
    rw [h]
    exact ⟨Bits.nat ha,Nat.cast_nonneg _,Nat.cast_le.mpr ha⟩
  exact ⟨Bits.sum fun i => (plays hf t i).mul (u i).1,
    Nat.ceil_le.mpr (range_ev hz (fun i => (u i).2)).2⟩

/-- Sum of sufficient component budgets for a reduced rational implementation.
The multiplier reserves scratch space for cross products, signs and carry bits.
Memory access, finite indexing and integer arithmetic have explicit unit prices. -/
def words (n b κ : ℕ) :=
  let j := 8*κ
  let t := innerBudget n j
  let m := oracleBits n b
  let c := diagonal n m j t
  let d := stored n m c
  let w := witnessBits n m j t
  16*(1+n+b+κ + n*n*(m+1) + certMax n j + weightSize n (Algorithmic.trials n)
    + centerBits n (Algorithmic.trials n) n + centerBits n t (4*n*j)
    + d + pivotTemp n m c d + w + 4*n*j + distSize n w
    + DPTime.ratioBits n + DPTime.scoreBits n b)

theorem wordCost (α β : ℕ) (ha : ∀ p, Bits b (A p)) (ht : Bits b τ) :
    let n := Fintype.card V
    let j := 8*κ
    let W := words n b κ
    let T := price α W
    let U := price β (inputSize n b)
    (∀ k ≤ n^2, schedule A τ Q κ k T U ≤ bitSchedule n κ b W α β) ∧
    ∀ r ≤ n^2, ∀ t < Algorithmic.trials n,
    let z := state A τ Q (certificate Q κ) r t
    let M := had A (Algorithmic.trial A τ Q z r).F
    (∀ i, Bits W (certificate Q κ M i / weights z i)) ∧
    ∀ N ∈ Arithmetic.calls A τ Q z r,
    let P := |rect N (Q N)|
    (∀ p, Bits (oracleBits n b) (N p)) ∧
    ∀ k < innerBudget n j, ∀ v, check N P j (history N P j k) = some v →
    ∀ i, Bits W (Quad.bound V j * Quad.dist v i) := by
  intro n j W T U
  refine ⟨(bitCost (Q := Q) (κ := κ) α β W ha ht).1,?_⟩
  intro r hr t htm z M
  constructor
  · intro i
    apply (updateBits (A := A) (τ := τ) (Q := Q) (κ := κ) r t i).mono
    have l : weightSize n t ≤ weightSize n (Algorithmic.trials n) := by
      unfold weightSize playSize; gcongr
    change certMax n j + weightSize n t ≤ _
    unfold W words j
    dsimp only
    omega
  · intro N h P
    refine ⟨uniform_calls (Q := Q) (κ := κ) ha ht r t hr htm N h,?_⟩
    intro k hk v he i
    apply (bounded_checks (Q := Q) (κ := κ) ha ht r t hr htm N h k hk v he i).mono
    unfold W words n
    dsimp only
    omega

end GraphRegularity.Cost
