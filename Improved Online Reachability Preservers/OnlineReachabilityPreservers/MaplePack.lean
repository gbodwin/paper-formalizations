import OnlineReachabilityPreservers.BirchObstruction

/-! Select supports subject to capacities on individual incidences and on nominated subsets. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Maple
open Finset Birch Larch
local notation "Before" => SourceAudit.BeforeIn
variable {V : Type*} [DecidableEq V] {U : Finset V} {F P : Finset (Finset V)}
variable {tags : Finset V → Finset (Finset V)} {q d b m D C : ℕ}

def uses (tags : Finset V → Finset (Finset V)) (P : Finset (Finset V)) (s : Finset V) :=
  P.filter (s ∈ tags ·)

def Fits (tags : Finset V → Finset (Finset V)) (P : Finset (Finset V)) (D C : ℕ) : Prop :=
  (∀ v, (Larch.star P v).card ≤ D) ∧ ∀ s, (uses tags P s).card ≤ C

def Blocked (tags : Finset V → Finset (Finset V)) (P : Finset (Finset V)) (D C : ℕ)
    (e : Finset V) : Prop :=
  (∃ v ∈ e, D ≤ (Larch.star P v).card) ∨ ∃ s ∈ tags e, C ≤ (uses tags P s).card

theorem extend (ok : Fits tags P D C) {e : Finset V} (free : ¬ Blocked tags P D C e) :
    Fits tags (insert e P) D C := by
  constructor
  · intro v
    simp only [Larch.star,filter_insert]
    split
    · rename_i h
      exact (card_insert_le ..).trans (Nat.lt_of_not_ge fun he => free (.inl ⟨v,h,he⟩))
    exact ok.1 v
  intro s
  simp only [uses,filter_insert]
  split
  · rename_i h
    exact (card_insert_le ..).trans (Nat.lt_of_not_ge fun he => free (.inr ⟨s,h,he⟩))
  exact ok.2 s

theorem maximal (tags : Finset V → Finset (Finset V)) (F : Finset (Finset V)) (D C : ℕ) :
    ∃ P ⊆ F, Fits tags P D C ∧ ∀ e ∈ F, e ∉ P → Blocked tags P D C e := by
  classical
  let options := F.powerset.filter fun P => Fits tags P D C
  have base : (∅ : Finset (Finset V)) ∈ options := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [Fits,Larch.star,uses]⟩
  obtain ⟨P,ok,top⟩ := exists_max_image options Finset.card ⟨_,base⟩
  obtain ⟨part,cap⟩ := mem_filter.mp ok
  have sub := mem_powerset.mp part
  refine ⟨P,sub,cap,?_⟩
  intro e m off
  by_contra h
  have le := top (insert e P) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset m sub),extend cap h⟩)
  rw [card_insert_of_notMem off] at le
  omega

end OnlineReachabilityPreservers.Maple
