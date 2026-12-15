import OnlineReachabilityPreservers.ZoneHaloPosition

/-! Convert a tag class to a sublist with exactly its assigned size. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.SevenRanks
open Finset Detour
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows kept : Fin p → List (Fin n)}
  {P A B C D E R S : Fin p} {x y z u v w t : Fin n}

open WindowPair
variable {s : Finset (Fin (n+1))} {tag : Fin (n+1) → ℕ} {a b : ℕ}

def fiber (rows kept : Fin p → List (Fin n)) (i : Fin p)
    (s : Finset (Fin (n+1))) (tag : Fin (n+1) → ℕ) (a : ℕ) :=
  (kept i).filter fun x => decide (pos (rows i) x ∈ s ∧ tag (pos (rows i) x) = a)

theorem mem : x ∈ fiber rows kept P s tag a ↔
    x ∈ kept P ∧ pos (rows P) x ∈ s ∧ tag (pos (rows P) x) = a := by simp [fiber]

theorem length (h : Core rows kept) (part : s ⊆ cells rows kept P)
    (tag : Fin (n+1) → ℕ) (a : ℕ) :
    (fiber rows kept P s tag a).length = (s.filter fun j => tag j = a).card := by
  have sub : (fiber rows kept P s tag a).Sublist (kept P) := List.filter_sublist
  have image : (fiber rows kept P s tag a).toFinset.image (pos (rows P)) =
      s.filter fun j => tag j = a := by
    ext j
    constructor
    · intro hj
      obtain ⟨y,on,rfl⟩ := mem_image.mp hj
      exact mem_filter.mpr (mem.mp (List.mem_toFinset.mp on)).2
    intro hj
    obtain ⟨hs,e⟩ := mem_filter.mp hj
    obtain ⟨y,on,rfl⟩ := mem_image.mp (part hs)
    exact mem_image.mpr ⟨y,List.mem_toFinset.mpr (mem.mpr ⟨List.mem_toFinset.mp on,hs,e⟩),rfl⟩
  rw [← image,card_image_of_injOn ((h.inj P).mono (show
    (↑(fiber rows kept P s tag a).toFinset : Set (Fin n)) ⊆ ↑(kept P).toFinset from
      fun _ hx => List.mem_toFinset.mpr (sub.subset (List.mem_toFinset.mp hx)))),
    List.toFinset_card_of_nodup (sub.nodup ((h.sub P).nodup (h.simple P)))]

theorem same (h : Core rows kept) {F : Test n p}
    (input : ∀ ⦃i u v l⦄, F i u v l → Before rows i v u)
    (sep : Separate (cells rows kept P) s tag (level rows kept F P))
    (on : x ∈ fiber rows kept P s tag a) (endOn : y ∈ fiber rows kept P s tag a)
    (other : z ∈ fiber rows kept P s tag b)
    (lo : score rows F P x ≤ (rows P).idxOf z)
    (hi : (rows P).idxOf z ≤ score rows F P y) : a = b := by
  obtain ⟨hx,sx,ex⟩ := mem.mp on
  obtain ⟨hy,sy,ey⟩ := mem.mp endOn
  obtain ⟨_,sz,ez⟩ := mem.mp other
  have left := monoRank (cells rows kept P) lo
  have right := monoRank (cells rows kept P) hi
  rw [← h.value input hx,← rank_pos h.toBase] at left
  rw [← h.value input hy,← rank_pos h.toBase] at right
  exact ey.symm.trans ((sep sy sx sz (ey.trans ex.symm) left right).symm.trans ez)

end OnlineReachabilityPreservers.SevenRanks
