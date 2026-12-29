import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Order.WellFounded
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! §2.3, Lemma 13. Finite uniform endpoint pairs. No measure theory or
independence axioms are used. The unused budget is the trailing stars-and-bars bucket. -/

namespace BodwinFlics
open Finset

section Bars
variable {L M : ℕ}

def prefixSteps (a : Fin L → ℕ) (i : Fin L) : ℕ :=
  ∑ j ∈ univ.filter (fun j => j ≤ i), a j

theorem prefixSteps_mono (a : Fin L → ℕ) : Monotone (prefixSteps a) := by
  intro i j hij
  apply sum_le_sum_of_subset
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.trans hij⟩

theorem prefixSteps_injective : Function.Injective (prefixSteps (L := L)) := by
  intro a b h
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    let S := univ.filter (fun j : Fin L => j ≤ i)
    have hi : i ∈ S := by simp [S]
    have hprev : ∑ j ∈ S.erase i, a j = ∑ j ∈ S.erase i, b j := by
      refine sum_congr rfl (fun j hj => ih j ?_)
      obtain ⟨hne,hmem⟩ := mem_erase.mp hj
      exact lt_of_le_of_ne (mem_filter.mp hmem).2 hne
    have hi' : S.sum a = S.sum b := congrFun h i
    rw [← add_sum_erase _ _ hi, ← add_sum_erase _ b hi, hprev] at hi'
    exact Nat.add_right_cancel hi'

def bar (a : Fin L → ℕ) (h : L + ∑ i, a i ≤ M) (i : Fin L) : Fin M :=
  ⟨i.val + prefixSteps a i, by
    have h₁ : prefixSteps a i ≤ ∑ j, a j := sum_le_sum_of_subset (filter_subset _ _)
    omega⟩

theorem bar_strict (a : Fin L → ℕ) (h : L + ∑ i, a i ≤ M) :
    StrictMono (bar a h) := by
  intro i j hij
  exact Nat.add_lt_add_of_lt_of_le hij (prefixSteps_mono a hij.le)

def bars (a : Fin L → ℕ) (h : L + ∑ i, a i ≤ M) :
    {s : Finset (Fin M) // s.card = L} :=
  ⟨univ.image (bar a h), by rw [card_image_of_injective _ (bar_strict a h).injective]; simp⟩

theorem bars_injective {a b : Fin L → ℕ} {ha : L + ∑ i, a i ≤ M}
    {hb : L + ∑ i, b i ≤ M} (h : bars a ha = bars b hb) : a = b := by
  have he : Set.range (bar a ha) = Set.range (bar b hb) := by
    have hs := congrArg (fun s : {s : Finset (Fin M) // s.card = L} => (s.val : Set (Fin M))) h
    simpa only [bars, coe_image, coe_univ, Set.image_univ] using hs
  have hf := ((bar_strict a ha).range_inj_of_wellFoundedLT (bar_strict b hb)).mp he
  apply prefixSteps_injective
  funext i
  exact Nat.add_left_cancel (congrArg Fin.val (congrFun hf i))

end Bars

/-- The two ordered incidences in each cluster, with positions in [0,b). -/
abbrev Endpoints (L b : ℕ) := Fin L → Fin b × Fin b

def gap {b : ℕ} (p : Fin b × Fin b) : ℕ :=
  (p.1.val - p.2.val) + (p.2.val - p.1.val)

def side {b : ℕ} (p : Fin b × Fin b) : Bool := decide (p.1 ≤ p.2)

theorem gap_injective {b : ℕ} {p q : Fin b × Fin b}
    (h₁ : p.1 = q.1) (h₂ : side p = side q) (h₃ : gap p = gap q) : p = q := by
  apply Prod.ext h₁
  unfold side at h₂
  unfold gap at h₃
  by_cases h : p.1 ≤ p.2
  · have : q.1 ≤ q.2 := of_decide_eq_true (h₂ ▸ decide_eq_true h)
    omega
  · have : ¬ q.1 ≤ q.2 := by
      intro hh
      exact h (of_decide_eq_true (h₂.trans (decide_eq_true hh)))
    omega

def stepCount {L b : ℕ} (x : Endpoints L b) := ∑ i, gap (x i)

/-- s = ε⁻¹. A short cycle must obey this exact integer budget. -/
def badAssignments (k c s : ℕ) :=
  (univ : Finset (Endpoints (2*k+2*c) (k*s))).filter
    (fun x => 2*c*s + stepCount x ≤ 2*k)

theorem endpoint_budget_bound (k c s : ℕ) (hs : 1 ≤ s) :
    (badAssignments k c s).card ≤
      (k*s)^(2*k+2*c) * 2^(2*k+2*c) * (4*k).choose (2*k+2*c) := by
  let L := 2*k+2*c
  let b := k*s
  let S := badAssignments k c s
  have budget (x : ↥S) : L + ∑ i, gap (x.val i) ≤ 4*k := by
    have hx : 2*c*s + stepCount x.val ≤ 2*k := (mem_filter.mp x.property).2
    have hc := Nat.le_mul_of_pos_right (2*c) hs
    unfold stepCount at hx
    dsimp [L]
    omega
  let code (x : ↥S) : ((Fin L → Fin b) × (Fin L → Bool)) ×
      {a : Finset (Fin (4*k)) // a.card = L} :=
    ((fun i => (x.val i).1, fun i => side (x.val i)), bars _ (budget x))
  have injective : Function.Injective code := by
    intro x y h
    have h₁ := congrArg (fun t => t.1.1) h
    have h₂ := congrArg (fun t => t.1.2) h
    have h₃ : (fun i => gap (x.val i)) = (fun i => gap (y.val i)) :=
      bars_injective (congrArg Prod.snd h)
    exact Subtype.ext (funext fun i =>
      gap_injective (congrFun h₁ i) (congrFun h₂ i) (congrFun h₃ i))
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_finset_len, Fintype.card_fin, L, b, S] using Fintype.card_le_of_injective code injective

/-- Lemma 13 as counts. Divide through by the positive sample size, s^L
and L! to obtain the bound (8ε)^L/L!, with L = 2k+2c. -/
theorem lemma13 (k c s : ℕ) (hs : 1 ≤ s) :
    (badAssignments k c s).card * (2*k+2*c).factorial * s^(2*k+2*c) ≤
      8^(2*k+2*c) * Fintype.card (Endpoints (2*k+2*c) (k*s)) := by
  let L := 2*k+2*c
  have hf : (4*k).choose L * L.factorial ≤ (4*k)^L := by
    rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow _ _
  calc
    _ ≤ (k*s)^L * 2^L * (4*k).choose L * L.factorial * s^L :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (endpoint_budget_bound k c s hs))
    _ = (k*s)^L * 2^L * ((4*k).choose L * L.factorial) * s^L := by ring
    _ ≤ (k*s)^L * 2^L * (4*k)^L * s^L :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hf)
    _ = 8^L * ((k*s)*(k*s))^L := by
      simp only [← mul_pow]
      congr 1
      ring
    _ = _ := by simp only [Endpoints, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, L]

end BodwinFlics
