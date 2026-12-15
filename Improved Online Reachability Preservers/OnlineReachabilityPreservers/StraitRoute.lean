import OnlineReachabilityPreservers.StraitDeficit
import OnlineReachabilityPreservers.SeparatorRadius

/-! A chain of incidences with an exact record of the labels used to
move. Labels on the two unused ends need not be recorded. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Separator
open Finset
variable {n p d l : ℕ} {E : Finset (Fin p × Fin n)} {x y z : Fin p × Fin n}
  {X V : Finset (Fin n)} {I J : Finset (Fin p)}

inductive Route (E : Finset (Fin p × Fin n)) :
    ℕ → Fin p × Fin n → Fin p × Fin n → Finset (Fin n) → Finset (Fin p) → Prop
  | stay {x : Fin p × Fin n} (on : x ∈ E) : Route E 0 x x ∅ ∅
  | vert {x y : Fin p × Fin n} (a : x ∈ E) (b : y ∈ E) (eq : x.2 = y.2) : Route E 1 x y {x.2} ∅
  | path {x y : Fin p × Fin n} (a : x ∈ E) (b : y ∈ E) (eq : x.1 = y.1) : Route E 1 x y ∅ {x.1}
  | join {d l : ℕ} {x y z : Fin p × Fin n} {V W : Finset (Fin n)} {J K : Finset (Fin p)} (a : Route E d x y V J) (b : Route E l y z W K) :
    Route E (d+l) x z (V ∪ W) (J ∪ K)
  | back {d : ℕ} {x y : Fin p × Fin n} {V : Finset (Fin n)} {J : Finset (Fin p)} (a : Route E d x y V J) : Route E d y x V J

theorem Route.walk (h : Route E d x y V J) : Walk E d x y := by
  induction h with
  | stay a => exact .stay a
  | vert a b eq => exact .next (.stay a) (.inr eq) b
  | path a b eq => exact .next (.stay a) (.inl eq) b
  | join _ _ u v => exact u.append v
  | back _ u => exact u.reverse

theorem Route.cost (h : Route E d x y V J) : V.card + J.card ≤ d := by
  induction h with
  | stay | vert | path => simp
  | @join a b _ _ _ V W J K _ _ u v =>
    have := card_union_le V W
    have := card_union_le J K
    omega
  | back _ u => exact u

def Avoid (E : Finset (Fin p × Fin n)) (X : Finset (Fin n)) (I : Finset (Fin p))
    (d : ℕ) (x y : Fin p × Fin n) : Prop :=
  ∃ l V J, Route E l x y V J ∧ l ≤ d ∧ Disjoint X V ∧ Disjoint I J

theorem Avoid.stay (on : x ∈ E) : Avoid E X I d x x :=
  ⟨0,∅,∅,.stay on,Nat.zero_le _,by simp,by simp⟩

theorem Avoid.extend (h : Avoid E X I d x y) (le : d ≤ l) : Avoid E X I l x y := by
  obtain ⟨_,_,_,r,c,u,v⟩ := h
  exact ⟨_,_,_,r,c.trans le,u,v⟩

theorem Avoid.join (a : Avoid E X I d x y) (b : Avoid E X I l y z) :
    Avoid E X I (d+l) x z := by
  obtain ⟨_,_,_,r,c,u,v⟩ := a
  obtain ⟨_,_,_,s,e,w,j⟩ := b
  exact ⟨_,_,_,r.join s,Nat.add_le_add c e,disjoint_union_right.mpr ⟨u,w⟩,
    disjoint_union_right.mpr ⟨v,j⟩⟩

theorem Avoid.back (a : Avoid E X I d x y) : Avoid E X I d y x := by
  obtain ⟨_,_,_,r,c,u,v⟩ := a
  exact ⟨_,_,_,r.back,c,u,v⟩

end OnlineReachabilityPreservers.Comparison.Separator
