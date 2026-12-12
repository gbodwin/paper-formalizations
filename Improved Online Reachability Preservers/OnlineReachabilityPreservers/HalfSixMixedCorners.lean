import OnlineReachabilityPreservers.HalfSixAvoidanceSample
import OnlineReachabilityPreservers.HalfSixArrivalTriangleCover

/-! A transitive triangle and a cyclic triangle on linear rows have at
least nine different incidences together. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.IncidenceSample
open Finset ForcedTurn
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [DecidableEq I] [DecidableEq V] {rows : I → List V}
  {P Q T A B C : I} {x y z a b c : V}

structure TransitiveTriple (rows : I → List V) (P Q T : I) (x y z : V) : Prop where
  pq : P ≠ Q
  pt : P ≠ T
  qt : Q ≠ T
  xy : Before rows P x y
  yz : Before rows Q y z
  xz : Before rows T x z

def LinearRows (rows : I → List V) : Prop :=
  ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y

variable (h : TransitiveTriple rows P Q T x y z)
include h

theorem transitive_card : (corners P Q T x y z).card = 6 := by
  simp [corners,card_insert_of_notMem,h.pq,h.pt,h.qt,listBefore_ne h.xy,listBefore_ne h.yz,
    (listBefore_ne h.xz).symm]

theorem transitive_step (ab : Before rows A a b)
    (ha : (A,a) ∈ corners P Q T x y z) (hb : (A,b) ∈ corners P Q T x y z) :
    (a=x ∧ b=y) ∨ (a=y ∧ b=z) ∨ (a=x ∧ b=z) := by
  have pq := h.pq
  have pt := h.pt
  have qt := h.qt
  have ne := listBefore_ne ab
  have l := h.xy.2.2
  have m := h.yz.2.2
  have n := h.xz.2.2
  have r := ab.2.2
  simp only [corners,mem_insert,mem_singleton,Prod.mk.injEq] at ha hb
  grind

theorem no_two_sides (one : LinearRows rows) (ab : Before rows A a b)
    (bc : Before rows B b c) (ca : Before rows C c a)
    (ha : (A,a) ∈ corners P Q T x y z) (hb : (A,b) ∈ corners P Q T x y z)
    (hb' : (B,b) ∈ corners P Q T x y z) (hc : (B,c) ∈ corners P Q T x y z) : False := by
  have s := transitive_step h ab ha hb
  have t := transitive_step h bc hb' hc
  have xy := listBefore_ne h.xy
  have yz := listBefore_ne h.yz
  have xz := listBefore_ne h.xz
  have ac : a=x ∧ c=z := by grind
  obtain ⟨rfl,rfl⟩ := ac
  by_cases eq : T = C
  · subst C
    exact (h.xz.2.2.trans ca.2.2).false
  exact xz (one eq h.xz.1 ca.2.1 h.xz.2.1 ca.1)

theorem shared (one : LinearRows rows) (ne : A ≠ B)
    (ar : A ∈ ({P,Q,T} : Finset I)) (br : B ∈ ({P,Q,T} : Finset I))
    (u : b ∈ rows A) (v : b ∈ rows B) :
    (A,b) ∈ corners P Q T x y z ∧ (B,b) ∈ corners P Q T x y z := by
  have hp := h.xy
  have hq := h.yz
  have ht := h.xz
  simp only [corners,mem_insert,mem_singleton,Prod.mk.injEq] at ar br ⊢
  rcases ar with rfl|rfl|rfl <;> rcases br with rfl|rfl|rfl <;> try contradiction
  all_goals
    first
    | have e := one h.pq u v hp.2.1 hq.1
    | have e := one h.pq v u hp.2.1 hq.1
    | have e := one h.pt u v hp.1 ht.1
    | have e := one h.pt v u hp.1 ht.1
    | have e := one h.qt u v hq.2.1 ht.2.1
    | have e := one h.qt v u hq.2.1 ht.2.1
  all_goals grind

theorem extra (one : LinearRows rows) (ab : Before rows A a b)
    (bc : Before rows B b c) (ca : Before rows C c a)
    (ac : A ≠ C) (ne : B ≠ C) (outside : C ∉ ({P,Q,T} : Finset I)) :
    9 ≤ (corners P Q T x y z ∪ corners A B C a b c).card := by
  let D := corners P Q T x y z
  let L : Finset (I × V) := {(A,a),(A,b),(B,b),(B,c)}
  have bad : ¬ L ⊆ D := by
    intro sub
    exact no_two_sides h one ab bc ca (sub (by simp [L])) (sub (by simp [L]))
      (sub (by simp [L])) (sub (by simp [L]))
  obtain ⟨t,ht,miss⟩ := not_subset.mp bad
  have tc : t.1 ≠ C := by
    simp only [L,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl <;> first | exact ac | exact ne
  have off (v : V) : (C,v) ∉ D := by
    simp only [mem_insert,mem_singleton] at outside
    simp only [D,corners,mem_insert,mem_singleton,Prod.mk.injEq]
    grind
  apply le_trans _ (card_le_card (show insert t (insert (C,c) (insert (C,a) D)) ⊆
      corners P Q T x y z ∪ corners A B C a b c from ?_))
  · have size : D.card = 6 := transitive_card h
    rw [card_insert_of_notMem,card_insert_of_notMem,card_insert_of_notMem,size]
    · exact off a
    · simp [off,listBefore_ne ca]
    · simp only [mem_insert,not_or]
      exact ⟨fun e => tc (congrArg Prod.fst e),fun e => tc (congrArg Prod.fst e),miss⟩
  intro i hi
  simp only [mem_insert] at hi
  rcases hi with rfl|rfl|rfl|e
  · exact mem_union_right _ (by simp only [L,mem_insert,mem_singleton] at ht
                                simp only [corners,mem_insert,mem_singleton]
                                tauto)
  · exact mem_union_right _ (by simp [corners])
  · exact mem_union_right _ (by simp [corners])
  exact mem_union_left _ e

theorem mixed_nine (one : LinearRows rows) (ab : Before rows A a b)
    (bc : Before rows B b c) (ca : Before rows C c a)
    (ab' : A ≠ B) (ac : A ≠ C) (ne : B ≠ C) :
    9 ≤ (corners P Q T x y z ∪ corners A B C a b c).card := by
  let S : Finset I := {P,Q,T}
  by_cases out : C ∈ S
  · by_cases j : B ∈ S
    · by_cases i : A ∈ S
      · obtain ⟨u,_⟩ := shared h one ac i out ab.1 ca.2.1
        obtain ⟨v,w⟩ := shared h one ab' i j ab.2.1 bc.1
        obtain ⟨t,_⟩ := shared h one ne j out bc.2.1 ca.1
        exact (no_two_sides h one ab bc ca u v w t).elim
      rw [rotate A B C,rotate C A B]
      exact extra h one bc ca ab ab'.symm ac.symm i
    rw [rotate A B C]
    exact extra h one ca ab bc ne.symm ab' j
  exact extra h one ab bc ca ac ne out

end OnlineReachabilityPreservers.IncidenceSample
