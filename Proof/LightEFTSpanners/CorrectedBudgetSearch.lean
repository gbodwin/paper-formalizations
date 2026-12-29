import LightEFTSpanners.CorrectedBudgetRun

/-! Binary search with a one-sided guarantee. The successful budgets
below a particular comparator need not form an interval. The upper
endpoint always passes and the lower endpoint never exceeds that
comparator's doubled cost. -/
namespace LightEFTSpanners.SeedBudget
open Finset SeedRounding

def midway (lo hi : ℕ) := (lo+hi)/2

def bisect (ok : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (fun _ hi => hi) (fun _ next lo hi =>
    let mid := midway lo hi
    if ok mid then next lo mid else next (mid+1) hi)

theorem bisect_step (ok : ℕ → Bool) (lo hi r : ℕ) :
    bisect ok (r+1) lo hi =
      if ok (midway lo hi) then bisect ok r lo (midway lo hi)
      else bisect ok r (midway lo hi+1) hi := rfl

theorem bisect_spec {ok : ℕ → Bool} {a : ℕ} (hg : ∀ b, a ≤ b → ok b = true)
    (r lo hi : ℕ) (hl : lo ≤ a) (hp : ok hi = true) (hw : hi < lo+2^r) :
    ok (bisect ok r lo hi) = true ∧ bisect ok r lo hi ≤ a := by
  induction r generalizing lo hi with
  | zero =>
    rw [pow_zero] at hw
    exact ⟨hp,show hi ≤ a by omega⟩
  | succ r ih =>
    rw [bisect_step]
    rw [pow_succ] at hw
    unfold midway
    split
    · rename_i ht
      exact ih _ _ hl ht (by omega)
    · rename_i ht
      have hn := mt (hg _) ht
      exact ih _ _ (by omega) hp (by omega)

variable {A : Type*} [DecidableEq A] {C : Set (Finset A)} {w : A → ℕ}
  {test : Probe A} {k : ℕ} {es : List A} {R : Finset A} {ok : Finset A → Bool}

def ceiling (es : List A) (w : A → ℕ) := 2*paid w es.toFinset

def best (es : List A) (w : A → ℕ) (test : Probe A) (ok : Finset A → Bool) :=
  let top := ceiling es w
  bisect (fun b => ok (attempt es test b)) (top.log2+1) 0 top

def seed (es : List A) (w : A → ℕ) (test : Probe A) (ok : Finset A → Bool) :=
  attempt es test (best es w test ok)

theorem best_spec [Fintype A] (h : Accurate es.toFinset C k w (es.length+1) test)
    (pg : Progress es.toFinset C k)
    (ho : ∀ F ⊆ es.toFinset, ok F = true ↔ Covers C k F)
    (hr : R ⊆ es.toFinset) (hc : Covers C k R) :
    ok (seed es w test ok) = true ∧ best es w test ok ≤ 2*paid w R := by
  let passes := fun b => ok (attempt es test b)
  have hh (b : ℕ) (hb : 2*paid w R ≤ b) : passes b = true :=
    (ho _ (loop_budget h _ _).1).mpr (loop_covers h pg hr hc hb)
  have ht : passes (ceiling es w) = true :=
    hh _ (Nat.mul_le_mul_left _ (sum_le_sum_of_subset hr))
  exact bisect_spec hh ((ceiling es w).log2+1) 0 _ (Nat.zero_le _) ht (by rw [Nat.zero_add]; exact Nat.lt_log2_self)

theorem seed_spec [Fintype A] (h : Accurate es.toFinset C k w (es.length+1) test)
    (pg : Progress es.toFinset C k) (ha : Covers C k es.toFinset)
    (ho : ∀ F ⊆ es.toFinset, ok F = true ↔ Covers C k F) :
    let F := seed es w test ok
    F ⊆ es.toFinset ∧ Covers C k F ∧ ∀ R ⊆ es.toFinset, Covers C k R → paid w F ≤ 2*paid w R := by
  have hs : seed es w test ok ⊆ es.toFinset := (loop_budget h _ _).1
  refine ⟨hs,(ho _ hs).mp (best_spec h pg ho Subset.rfl ha).1,?_⟩
  intro R hr hc
  exact (attempt_cost h _).trans (best_spec h pg ho hr hc).2

end LightEFTSpanners.SeedBudget
