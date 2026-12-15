import OnlineReachabilityPreservers.YewPairs

/-! A local region pays only for ordered endpoint pairs without a forward comparison. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Yew
open Finset HalfCrossing
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows : Fin p → List (Fin n)}

structure Region (rows : Fin p → List (Fin n)) where
  has : Corner rows → Prop
  middle : Finset (Fin n)
  inside : ∀ t, has t → t.y ∈ middle

def Hole (R : Region rows) (x z : Fin n) : Prop :=
  (¬ ∃ r, Before rows r x z) ∧
    ∃ t u, R.has t ∧ R.has u ∧ t.y = u.y ∧ Disjoint (marks t) (marks u) ∧ t.x = x ∧ u.z = z

noncomputable def holes (R : Region rows) :=
  (univ : Finset (Fin n × Fin n)).filter fun e => Hole R e.1 e.2

def box (rows : Fin p → List (Fin n)) (X Y Z : Finset (Fin n)) : Region rows where
  has t := t.x ∈ X ∧ t.y ∈ Y ∧ t.z ∈ Z
  middle := Y
  inside _ h := h.2.1

theorem box_bound (rows : Fin p → List (Fin n)) (X Y Z : Finset (Fin n)) :
    (holes (box rows X Y Z)).card ≤ X.card * Z.card := by
  rw [← card_product]
  apply card_le_card
  rintro ⟨x,z⟩ h
  obtain ⟨_,t,u,ht,hu,_,_,e,g⟩ := (mem_filter.mp h).2
  exact mem_product.mpr ⟨e ▸ ht.1,g ▸ hu.2.2⟩

variable {L : Type} {f : L → Corner rows}

theorem Packed.inject (h : Packed f) (one : Unique rows) (free : HalfBridgeFree (Before rows) 5)
    (R : Region rows) (s : Finset L) (inside : ∀ a ∈ s, R.has (f a)) :
    (switches f s).card ≤ (holes R).card := by
  apply card_le_card_of_injOn (fun e => ((f e.1).x,(f e.2).z))
  · rintro ⟨a,b⟩ m
    obtain ⟨ha,hb,ne,u⟩ := switched.mp m
    refine mem_filter.mpr ⟨mem_univ _,?_,f a,f b,inside a ha,inside b hb,u,h a b ne,rfl,rfl⟩
    rintro ⟨r,step⟩
    exact (h.mix ne u).no_forward one free step
  rintro ⟨a,b⟩ m ⟨c,d⟩ l e
  obtain ⟨_,_,ne,u⟩ := switched.mp m
  obtain ⟨_,_,diff,v⟩ := switched.mp l
  obtain ⟨x,z⟩ := Prod.mk.inj e
  obtain ⟨ac,bd⟩ := h.recover one free ne diff u v x z
  exact Prod.ext ac bd

end OnlineReachabilityPreservers.Yew
