import OnlineReachabilityPreservers.ZoneHaloSort

/-! Measure both scores by insertion ranks among the surviving positions, keeping the original comparisons. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.SevenRanks
open Finset Detour
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows kept : Fin p → List (Fin n)}
  {P A B C D E R S : Fin p} {x y z u v w t : Fin n}

open WindowPair

def pos (l : List (Fin n)) (x : Fin n) : Fin (n+1) :=
  ⟨min n (l.idxOf x),Nat.lt_succ_of_le (min_le_left ..)⟩

def cells (rows kept : Fin p → List (Fin n)) (i : Fin p) :=
  (kept i).toFinset.image (pos (rows i))

def insertRank (s : Finset (Fin (n+1))) (d : ℕ) := (s.filter fun j => j.val < d).card

theorem monoRank (s : Finset (Fin (n+1))) : Monotone (insertRank s) :=
  fun _ _ le => card_le_card ((fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,lt_of_lt_of_le (mem_filter.mp h).2 le⟩))

theorem pos_val {l : List (Fin n)} (nd : l.Nodup) (x : Fin n) : (pos l x).val = l.idxOf x :=
  min_eq_right (List.idxOf_le_length.trans (by simpa using nd.length_le_card))

theorem Core.inj (h : Core rows kept) (P : Fin p) :
    Set.InjOn (pos (rows P)) ↑(kept P).toFinset := by
  intro x hx y _ eq
  have e := congrArg Fin.val eq
  rw [pos_val (h.simple _),pos_val (h.simple _)] at e
  exact (List.idxOf_inj ((h.sub P).subset (List.mem_toFinset.mp hx))).mp e

theorem Core.count (h : Core rows kept) (P : Fin p) :
    (cells rows kept P).card = (kept P).length :=
  (card_image_of_injOn (h.inj P)).trans (List.toFinset_card_of_nodup ((h.sub P).nodup (h.simple P)))

noncomputable def level (rows kept : Fin p → List (Fin n)) (F : Test n p)
    (i : Fin p) (j : Fin (n+1)) :=
  let s := cells rows kept i
  if h : j.val < (rows i).length then
    min (insertRank s (score rows F i (rows i)[j.val])) (rank s j)
  else 0

theorem below (rows kept : Fin p → List (Fin n)) (F : Test n p) (i : Fin p) (j : Fin (n+1)) :
    level rows kept F i j ≤ rank (cells rows kept i) j := by
  unfold level
  dsimp only
  split
  · exact min_le_right ..
  exact Nat.zero_le _

theorem rank_pos (h : Base rows) (P : Fin p) (x : Fin n) (s : Finset (Fin (n+1))) :
    rank s (pos (rows P) x) = insertRank s ((rows P).idxOf x) := by
  rw [← pos_val (h.simple P) x]
  rfl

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


end OnlineReachabilityPreservers.SevenRanks
