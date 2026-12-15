import OnlineReachabilityPreservers.SeatExact

/-! At a vertex, the first label of one crossing determines the only
possible target. Closed rings must consist entirely of dual positions. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Seat
open Finset River
open scoped Classical
variable {n p W : ℕ} {rows : Fin p → List (Fin n)} {x : Fin n}

theorem single (rows : Fin p → List (Fin n)) (W : ℕ) (x : Fin n) :
    Single (DoubleTurn rows W x) (column rows W x) := by
  intro i hi j _ k _ ij ik
  obtain ⟨z,B,C,D,ret,lt⟩ := (mem_column.mp hi).2
  exact (ij z B C D ret lt).1.symm.trans (ik z B C D ret lt).1

theorem off (i) (hi : i ∈ column rows W x) : ¬DoubleTurn rows W x i i := by
  intro ii
  obtain ⟨z,B,C,D,ret,lt⟩ := (mem_column.mp hi).2
  exact ret.2.1 (ii z B C D ret lt).1.symm

theorem dual {c : Finset (Fin p)} (sub : c ⊆ column rows W x)
    (h : Closed (DoubleTurn rows W x) c) : c ⊆ both rows W x := by
  intro j hj
  obtain ⟨i,hi,e⟩ := h.2 j hj
  exact mem_filter.mpr ⟨sub hj,e.landing (sub hi)⟩

def Selection (rows : Fin p → List (Fin n)) (W : ℕ) (S : Fin n → Finset (Fin p)) :=
  ∀ x, S x ⊆ column rows W x ∧ Free (DoubleTurn rows W x) (S x)

def Loss (rows : Fin p → List (Fin n)) (W : ℕ) (k : Fin n → ℕ) :=
  ∀ x, Pack (DoubleTurn rows W x) (column rows W x) (k x)

theorem bound {S k} (keep : Selection rows W S) (pay : Loss rows W k) :
    (∑ x, (S x).card) + ∑ x, k x ≤ tally rows W := by
  rw [← sum_add_distrib]
  exact sum_le_sum fun x _ => (pay x).bound (single rows W x) (keep x).1 (keep x).2

theorem attain (rows : Fin p → List (Fin n)) (W : ℕ) :
    ∃ S k, Selection rows W S ∧ Loss rows W k ∧
      (∑ x, (S x).card) + ∑ x, k x = tally rows W := by
  choose S sub valid k charge eq using fun x =>
    exact_cost _ (single rows W x) (fun i hi => off i hi)
  refine ⟨S,k,fun x => ⟨sub x,valid x⟩,charge,?_⟩
  rw [← sum_add_distrib]
  exact sum_congr rfl fun x _ => eq x

theorem enough (rows : Fin p → List (Fin n)) (W q : ℕ) :
    (∃ S, Selection rows W S ∧ q ≤ ∑ x, (S x).card) ↔
      ∀ k, Loss rows W k → q + ∑ x, k x ≤ tally rows W := by
  constructor
  · rintro ⟨S,ok,ge⟩ k pay
    exact (Nat.add_le_add_right ge _).trans (bound ok pay)
  intro h
  obtain ⟨S,k,ok,pay,eq⟩ := attain rows W
  specialize h k pay
  exact ⟨S,ok,by omega⟩

end OnlineReachabilityPreservers.Seat
