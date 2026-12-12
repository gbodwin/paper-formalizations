import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The residual LP interface for uniform relative survivable network
design (Dinitz et al., Appendix D). The loop buys the entire half-support
in each iteration. The cut family is proof data only. The executable
oracle must still be constructed and its work bounded. -/
namespace LightEFTSpanners.SeedRounding
open Finset
variable {α : Type*} [DecidableEq α]

def Covers (C : Set (Finset α)) (k : ℕ) (F : Finset α) : Prop :=
  ∀ D ∈ C, min k D.card ≤ (D ∩ F).card

def fraction (F : Finset α) (x : α → ℚ) (e : α) : ℚ :=
  if e ∈ F then 1 else x e

def Feasible (C : Set (Finset α)) (k : ℕ) (F : Finset α) (x : α → ℚ) : Prop :=
  (∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧
  ∀ D ∈ C, (min k D.card : ℕ) ≤ ∑ e ∈ D, fraction F x e

def remaining (E F : Finset α) (w x : α → ℚ) : ℚ :=
  ∑ e ∈ E, if e ∈ F then 0 else w e * x e

def buy (E F : Finset α) (x : α → ℚ) : Finset α :=
  F ∪ E.filter (fun e => 1 ≤ 2*x e)

/-- No integral comparator, fault certificate or output approximation
is supplied by this interface. The last field is the half-variable
property needed from an optimal basic solution when coverage is deficient. -/
structure SolverSpec (E : Finset α) (C : Set (Finset α)) (k : ℕ)
    (w : α → ℚ) (solve : Finset α → α → ℚ) : Prop where
  feasible : ∀ F ⊆ E, Feasible C k F (solve F)
  minimum : ∀ F ⊆ E, ∀ y, Feasible C k F y →
    remaining E F w (solve F) ≤ remaining E F w y
  progress : ∀ F ⊆ E, ¬ Covers C k F → ∃ e ∈ E, e ∉ F ∧ 1 ≤ 2 * solve F e

/-- Return the purchased edges and number of solver calls. -/
def run (E : Finset α) (solve : Finset α → α → ℚ) :
    ℕ → Finset α → Finset α × ℕ :=
  Nat.rec (fun F => (F,0)) (fun _ more F =>
    let T := buy E F (solve F)
    if T = F then (F,1) else
    let z := more T
    (z.1,z.2+1))

theorem run_succ (E : Finset α) (solve : Finset α → α → ℚ) (fuel : ℕ) (F : Finset α) :
    run E solve (fuel+1) F =
    let T := buy E F (solve F)
    if T = F then (F,1) else
    let z := run E solve fuel T
    (z.1,z.2+1) := rfl

theorem calls_le (E : Finset α) (solve : Finset α → α → ℚ) (fuel : ℕ) (F : Finset α) :
    (run E solve fuel F).2 ≤ fuel := by
  induction fuel generalizing F with
  | zero => simp [run]
  | succ fuel ih =>
    rw [run_succ]
    dsimp only
    split
    · omega
    · exact Nat.succ_le_succ (ih _)

variable {E F T : Finset α} {C : Set (Finset α)} {k : ℕ} {w x : α → ℚ}

theorem feasible_mono (hx : Feasible C k F x) (h : F ⊆ T) : Feasible C k T x := by
  refine ⟨hx.1,fun D hd => (hx.2 D hd).trans (sum_le_sum ?_)⟩
  intro e _
  by_cases hf : e ∈ F
  · simp [fraction,hf,h hf]
  · by_cases ht : e ∈ T
    · simpa [fraction,hf,ht] using (hx.1 e).2
    · simp [fraction,hf,ht]

theorem remaining_nonneg (hw : ∀ e ∈ E, 0 ≤ w e) (hx : Feasible C k F x) :
    0 ≤ remaining E F w x := by
  apply sum_nonneg
  intro e he
  split
  · exact le_rfl
  · exact mul_nonneg (hw e he) (hx.1 e).1

private theorem paid_eq (w : α → ℚ) (hf : F ⊆ E) :
    ∑ e ∈ F, w e = ∑ e ∈ E, if e ∈ F then w e else 0 := by
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hf]

theorem buy_budget (hw : ∀ e ∈ E, 0 ≤ w e) (hf : F ⊆ E) (x : α → ℚ) :
    (∑ e ∈ buy E F x, w e) + 2*remaining E (buy E F x) w x ≤
      (∑ e ∈ F, w e) + 2*remaining E F w x := by
  have ht : buy E F x ⊆ E := union_subset hf (filter_subset _ _)
  rw [paid_eq w ht,paid_eq w hf]
  unfold remaining
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro e he
  by_cases hF : e ∈ F
  · have hm : e ∈ buy E F x := mem_union_left _ hF
    simp [hF,hm]
  · by_cases hm : e ∈ buy E F x
    · have hhalf := (mem_filter.mp ((mem_union.mp hm).resolve_left hF)).2
      simp only [hm,hF,ite_true,ite_false,mul_zero,add_zero,zero_add]
      nlinarith [mul_le_mul_of_nonneg_left hhalf (hw e he)]
    · simp [hF,hm]

theorem run_spec {solve : Finset α → α → ℚ} (hs : SolverSpec E C k w solve)
    (hw : ∀ e ∈ E, 0 ≤ w e) (fuel : ℕ) (hf : F ⊆ E)
    (hn : E.card ≤ F.card + fuel) (hx : Feasible C k F x) :
    let out := (run E solve fuel F).1
    out ⊆ E ∧ Covers C k out ∧
      (∑ e ∈ out, w e) ≤ (∑ e ∈ F, w e) + 2*remaining E F w x := by
  have halt (S : Finset α) (hS : S ⊆ E) (h : buy E S (solve S) = S) :
      Covers C k S := by
    by_contra hc
    obtain ⟨e,he,hn,hh⟩ := hs.progress S hS hc
    exact hn (h ▸ (show e ∈ buy E S (solve S) from mem_union_right _ (mem_filter.mpr ⟨he,hh⟩)))
  induction fuel generalizing F x with
  | zero =>
    have he : buy E F (solve F) ⊆ E := union_subset hf (filter_subset _ _)
    have eq := eq_of_subset_of_card_le hf (by omega : E.card ≤ F.card)
    have hb := le_antisymm (show buy E F (solve F) ⊆ F from eq.symm ▸ he)
      (show F ⊆ buy E F (solve F) from subset_union_left)
    exact ⟨hf,halt F hf hb,le_add_of_nonneg_right (mul_nonneg (by decide)
      (remaining_nonneg hw hx))⟩
  | succ fuel ih =>
    rw [run_succ]
    dsimp only
    split
    · rename_i h
      exact ⟨hf,halt F hf h,le_add_of_nonneg_right (mul_nonneg (by decide)
        (remaining_nonneg hw hx))⟩
    · rename_i h
      let S := buy E F (solve F)
      have hS : S ⊆ E := union_subset hf (filter_subset _ _)
      have hfS : F ⊆ S := subset_union_left
      have hcard : F.card < S.card := card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨hfS,Ne.symm h⟩)
      have hy := feasible_mono (hs.feasible F hf) hfS
      obtain ⟨hout,hc,hcost⟩ := ih hS (by omega) hy
      refine ⟨hout,hc,hcost.trans ((buy_budget hw hf (solve F)).trans ?_)⟩
      exact add_le_add_right (mul_le_mul_of_nonneg_left (hs.minimum F hf x hx) (by decide)) _

end LightEFTSpanners.SeedRounding

namespace LightEFTSpanners.SeedRounding
open Finset
variable {α : Type*} [DecidableEq α]

def bit (R : Finset α) (e : α) : ℚ := if e ∈ R then 1 else 0

theorem bit_feasible {C : Set (Finset α)} {k : ℕ} {R : Finset α}
    (hr : Covers C k R) : Feasible C k ∅ (bit R) := by
  constructor
  · intro e
    unfold bit
    split <;> norm_num
  · intro D hd
    simp only [fraction,notMem_empty,ite_false,bit]
    rw [← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast hr D hd

theorem bit_cost {R E : Finset α} (h : R ⊆ E) (w : α → ℚ) :
    remaining E ∅ w (bit R) = ∑ e ∈ R, w e := by
  rw [paid_eq w h]
  unfold remaining
  apply sum_congr rfl
  intro e _
  by_cases he : e ∈ R <;> simp [he,bit]

def seed (E : Finset α) (solve : Finset α → α → ℚ) :=
  run E solve E.card ∅

/-- The same run competes with every feasible integral edge set. Neither
the integral set nor its weight is a parameter of the program. -/
theorem seed_spec {E : Finset α} {C : Set (Finset α)} {k : ℕ} {w : α → ℚ}
    {solve : Finset α → α → ℚ} (hs : SolverSpec E C k w solve)
    (hw : ∀ e ∈ E, 0 ≤ w e) (he : Covers C k E) :
    (seed E solve).1 ⊆ E ∧ Covers C k (seed E solve).1 ∧
    (seed E solve).2 ≤ E.card ∧
    ∀ R ⊆ E, Covers C k R → (∑ e ∈ (seed E solve).1, w e) ≤ 2*∑ e ∈ R, w e := by
  have all (R : Finset α) (hr : R ⊆ E) (hc : Covers C k R) :=
    run_spec hs hw E.card (empty_subset E) (by simp) (bit_feasible hc)
  have h := all E (Subset.refl _) he
  refine ⟨h.1,h.2.1,calls_le E solve E.card ∅,?_⟩
  intro R hr hc
  simpa only [seed,sum_empty,zero_add,bit_cost hr] using (all R hr hc).2.2
end LightEFTSpanners.SeedRounding
