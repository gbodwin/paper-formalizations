import OnlineReachabilityPreservers.WideBudgetFull

/-! Passing from arbitrary lists to the two conventions for exact maxima.
The output can keep distinct, nonempty paths when the input has them. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.WideBudget
open Finset
variable {n p k : ℕ} {mode : Bool}

/-- The two starting-average results use the input's exclusion rule on
both sides. True denotes half exclusion and false denotes full exclusion. -/
def Region (mode : Bool) (n p k : ℕ) :=
  if mode then 6 ≤ k ∧ HalfRange n p (k-4)
  else 7 ≤ k ∧ FullRange n p (k-5)

theorem Region.basic (band : Region mode n p k) : 2 ≤ k ∧ n ≤ p := by
  cases mode
  · obtain ⟨large,room,_⟩ : 7 ≤ k ∧ FullRange n p (k-5) := band
    exact ⟨by omega,(Nat.le_mul_of_pos_left n (by unfold lengthFactor; omega)).trans room⟩
  obtain ⟨large,room,_⟩ : 6 ≤ k ∧ HalfRange n p (k-4) := band
  have := Nat.mul_le_mul_left (11*n) (show 1 ≤ k-4+6 by omega)
  exact ⟨by omega,by omega⟩

theorem indexed (band : Region mode n p k) (hn : 0 < n) (hp : 0 < p)
    (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (ok : localOrderAdmissible mode k rows) (long : p ≤ ∑ i, (rows i).length) :
    Clean mode n p k (∑ i, (rows i).length) := by
  cases mode
  · obtain ⟨large,r⟩ : 7 ≤ k ∧ FullRange n p (k-5) := band
    have eq : k-5+5 = k := by omega
    rw [← eq] at ok ⊢
    exact full rows ss ok (by omega) hn hp r long
  obtain ⟨large,r⟩ : 6 ≤ k ∧ HalfRange n p (k-4) := band
  have eq : k-4+4 = k := by omega
  rw [← eq] at ok ⊢
  exact half rows ss ok (by omega) hn hp r long

def DistinctClean (mode : Bool) (n p k M : ℕ) :=
  ∃ v ≤ n, ∃ q ≤ p, ∃ out : Fin q → List (Fin v),
    Function.Injective out ∧ (∀ i, out i ≠ []) ∧ (∀ i, (out i).Nodup) ∧
    localOrderAdmissible mode k out ∧
    M ≤ 294*(∑ i, (out i).length) ∧ (∑ i, (out i).length) ≤ M ∧ frozenListCaps n p M out

theorem literal (band : Region mode n p k) (hn : 0 < n) (hp : 0 < p)
    (rows : Fin p → List (Fin n)) (different : Function.Injective rows)
    (path : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (ok : localOrderAdmissible mode k rows) :
    DistinctClean mode n p k (∑ i, (rows i).length) := by
  have long : p ≤ ∑ i, (rows i).length := calc
    p = ∑ _i : Fin p, 1 := by simp
    _ ≤ _ := sum_le_sum fun i _ => List.length_pos_iff.mpr (path i).1
  exact regularization_list_frozen_distinct_of_indexed (retention := 294)
    rows different (fun i => (path i).1) (fun i => (path i).2) ok band.basic.1 hn hp
    (band.basic.2.trans long) (by decide) (indexed band hn hp rows (fun i => (path i).2) ok)

theorem indexed_maximum (band : Region mode n p k) (hn : 0 < n) (hp : 0 < p) :
    ∃ rows : Fin p → List (Fin n), (∀ i, (rows i).Nodup) ∧ localOrderAdmissible mode k rows ∧
      (∀ other : Fin p → List (Fin n), (∀ i, (other i).Nodup) → localOrderAdmissible mode k other →
        (∑ i, (other i).length) ≤ ∑ i, (rows i).length) ∧
      Clean mode n p k (∑ i, (rows i).length) := by
  obtain ⟨rows,ss,ok,top,_,long⟩ := localOrderExtremal_isDense n p k mode hn hp
  exact ⟨rows,ss,ok,top,indexed band hn hp rows ss ok long⟩

/-- Includes the exact half maximum for Lemma 23 and the exact full
maximum for the full-input version of Lemma 39. -/
theorem literal_maximum (band : Region mode n p k) (hn : 0 < n) (hp : 0 < p)
    (feasible : ∃ rows : Fin p → List (Fin n), Function.Injective rows ∧
      (∀ i, rows i ≠ [] ∧ (rows i).Nodup) ∧ localOrderAdmissible mode k rows) :
    ∃ rows : Fin p → List (Fin n), Function.Injective rows ∧
      (∀ i, rows i ≠ [] ∧ (rows i).Nodup) ∧ localOrderAdmissible mode k rows ∧
      (∀ other : Fin p → List (Fin n), Function.Injective other →
        (∀ i, other i ≠ [] ∧ (other i).Nodup) → localOrderAdmissible mode k other →
        (∑ i, (other i).length) ≤ ∑ i, (rows i).length) ∧
      DistinctClean mode n p k (∑ i, (rows i).length) := by
  obtain ⟨rows,d,v,ok,top,_⟩ := localOrderDistinctExtremal_isDense mode hp feasible
  exact ⟨rows,d,v,ok,top,literal band hn hp rows d v ok⟩

end OnlineReachabilityPreservers.WideBudget
