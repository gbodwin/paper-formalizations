import OnlineReachabilityPreservers.BirchScore
import OnlineReachabilityPreservers.FrozenCappedRectangle

/-! Pay both lower thresholds within the selected rectangle. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Birch
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [LinearOrder I] [LinearOrder V] {rows : I → List V}
variable [Fintype I] [Fintype V] {half : Bool} {k n p M : ℕ} {A : Finset V} {B : Finset I}

theorem peel (ss : ∀ i, (rows i).Nodup)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (width : ∀ i, (rows i).length ≤ 4*M/p)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ 4*M/n)
    (upper : (∑ i, (rows i).length) ≤ M)
    (va : A.card ≤ n) (pb : B.card ≤ p)
    {U : Finset (I × V)} (inc : U ⊆ cells rows A B) (paid : Pays rows half k M U) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ 120*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  obtain ⟨S,sub,share,ok⟩ := selection paid
  classical
  have ok' (e) (m : e ∈ supports rows half k (cells rows A B)) (le : e ⊆ S) : False :=
    ok e (mem_filter.mpr ⟨mem_powerset.mpr (le.trans sub),(mem_filter.mp m).2⟩) le
  obtain ⟨kept,part,legal,equal⟩ := extract ss (sub.trans inc) ok'
  refine regularization_list_frozen_of_capped_rectangle kept (fun i => (part i).nodup (ss i))
    legal hn hp dense long (by decide) (fun i => (part i).length_le.trans (width i)) ?_
    ((sum_le_sum fun i _ => (part i).length_le).trans upper) A B va pb ?_
  · intro v
    apply le_trans _ (degree v)
    apply card_le_card
    intro i m
    simp only [occurrences,mem_filter,mem_univ,true_and,List.mem_toFinset] at m ⊢
    exact (part i).subset m
  · rw [← count,equal]
    have cap {n l : ℕ} (hn : 0 < n) (h : l ≤ n) :
        (M:ℝ)/(4*(n:ℝ))*l ≤ (M:ℝ)/4 := by
      rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
      have le : (l:ℝ) ≤ n := by exact_mod_cast h
      nlinarith [mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α := ℝ) M)]
    have enough : 61*(M:ℝ) ≤ 120*S.card := by exact_mod_cast share
    push_cast
    linarith [cap hn va,cap hp pb]

end OnlineReachabilityPreservers.Birch
