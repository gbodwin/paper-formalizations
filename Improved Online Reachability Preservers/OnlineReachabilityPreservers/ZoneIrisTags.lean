import OnlineReachabilityPreservers.ZoneIrisSplit

/-! Insertion ranks for the protected sublist. The same lower-rank packing applies after the vertex cut. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.EightRanks
open Finset Detour
open SevenRanks (Base Test Last score score_ge Saved apart)
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows kept : Fin p → List (Fin n)}
  {P A B C D E R S : Fin p} {x y z u v w t : Fin n}

open SevenRanks (pos pos_val cells insertRank monoRank rank_pos level mem fiber)
open WindowPair

theorem Core.inj (h : Core rows kept) (P : Fin p) :
    Set.InjOn (pos (rows P)) ↑(kept P).toFinset := by
  intro x hx y _ eq
  have e := congrArg Fin.val eq
  rw [pos_val (h.simple _),pos_val (h.simple _)] at e
  exact (List.idxOf_inj ((h.sub P).subset (List.mem_toFinset.mp hx))).mp e

theorem Core.count (h : Core rows kept) (P : Fin p) :
    (cells rows kept P).card = (kept P).length :=
  (card_image_of_injOn (h.inj P)).trans (List.toFinset_card_of_nodup ((h.sub P).nodup (h.simple P)))

theorem Core.value (h : Core rows kept) {F : Test n p}
    (input : ∀ ⦃i u v l⦄, F i u v l → Before rows i v u) (on : x ∈ kept P) :
    level rows kept F P (pos (rows P) x) =
      insertRank (cells rows kept P) (score rows F P x) := by
  have orig := (h.sub P).subset on
  have lt := List.idxOf_lt_length_iff.mpr orig
  have fit : (pos (rows P) x).val < (rows P).length := by rwa [pos_val (h.simple _)]
  have bound : score rows F P x ≤ (rows P).idxOf x := by
    apply rowStartRank_le _ orig
    rintro y ⟨l,w⟩ e
    exact (input w).2.2.not_ge e.2.2.le
  unfold level
  dsimp only
  simp only [fit,↓reduceDIte,rank_pos h.toBase]
  have same : (rows P)[(pos (rows P) x).val] = x := by
    simp only [pos_val (h.simple P)]
    exact List.getElem_idxOf lt
  rw [same,min_eq_left (monoRank _ bound)]


variable {s : Finset (Fin (n+1))} {tag : Fin (n+1) → ℕ} {a b : ℕ}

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

end OnlineReachabilityPreservers.EightRanks
