import DynamicSpanners.Prefix

namespace DynamicSpanners
open Finset
variable {V : Type*} [LinearOrder V]

theorem first_unique {d : ℕ} {s a : Finset V} (sub : a ⊆ s)
    (size : a.card = min d s.card) (before : ∀ x ∈ a, ∀ y ∈ s, y ∉ a → x < y) :
    a = first d s := by
  have eq : a.card = (first d s).card := by rw [size,first_size]
  apply eq_of_subset_of_card_le _ eq.ge
  intro x hx
  by_contra no
  have strict : ¬ first d s ⊆ a :=
    fun h => no ((eq_of_subset_of_card_le h eq.le).symm ▸ hx)
  obtain ⟨y,hy,m⟩ := not_subset.mp strict
  exact lt_asymm (before _ hx _ (first_sub _ _ hy) m) (earlier hy (sub hx) no)

theorem first_insert {d : ℕ} {s : Finset V} (v : V) :
    first d (insert v s) = first d (insert v (first d s)) := by
  by_cases short : s.card ≤ d
  · rw [first_all short]
  have left : first d (insert v s) ⊆ insert v (first d s) := by
    intro x h
    by_cases m : x ∈ first d s
    · exact mem_insert_of_mem m
    · have b := first_new (subset_insert v s) d (mem_sdiff.mpr ⟨h,m⟩)
      exact mem_insert.mpr (.inl ((mem_insert.mp (mem_sdiff.mp b).1).resolve_right
        (mem_sdiff.mp b).2))
  have incl : insert v (first d s) ⊆ insert v s := insert_subset_insert v (first_sub d s)
  have full : (first d (insert v s)).card = d := by
    rw [first_size, min_eq_left ((le_of_not_ge short).trans (card_le_card (subset_insert v s)))]
  exact first_unique left (by rw [full,min_eq_left (full.ge.trans (card_le_card left))])
    (fun _ h _ m n => earlier h (incl m) n)

def clip (d : ℕ) (s : Finset V) :=
  if h : d < s.card then s.erase (s.max' (card_pos.mp (Nat.zero_lt_of_lt h))) else s

theorem clip_correct (d : ℕ) (s : Finset V) (h : s.card ≤ d+1) : clip d s = first d s := by
  unfold clip
  split
  next gt =>
    have pos := card_pos.mp (Nat.zero_lt_of_lt gt)
    apply first_unique (erase_subset ..)
    · rw [card_erase_of_mem (max'_mem s pos)]
      omega
    · intro x hx y hy no
      obtain ⟨ne,m⟩ := mem_erase.mp hx
      have eq : y = s.max' pos := by by_contra k; exact no (mem_erase.mpr ⟨k,hy⟩)
      rw [eq]
      exact lt_of_le_of_ne (le_max' _ _ m) ne
  next small => exact (first_all (le_of_not_gt small)).symm

theorem push_correct (d : ℕ) (s : Finset V) (v : V) :
    clip d (insert v (first d s)) = first d (insert v s) := by
  rw [first_insert v]
  apply clip_correct
  exact (card_insert_le ..).trans (by rw [first_size]; omega)

def pull (a b : Finset V) (v : V) :=
  if v ∈ a then
    if h : b.Nonempty then insert (b.min' h) (a.erase v)
    else a.erase v
  else a

theorem pull_correct (d : ℕ) (s : Finset V) (v : V) :
    pull (first d s) (s \ first d s) v = first d (s.erase v) := by
  have sub := first_sub d s
  have size := first_size d s
  unfold pull
  split
  next old =>
    have pos := card_pos.mpr (show (first d s).Nonempty from ⟨v,old⟩)
    have present := sub old
    split
    next h =>
      let x := (s \ first d s).min' h
      have xm : x ∈ s \ first d s := min'_mem _ h
      obtain ⟨xs,notin⟩ := mem_sdiff.mp xm
      have xv : x ≠ v := by rintro rfl; contradiction
      have gt : d < s.card := lt_of_not_ge fun le =>
        notin (by rw [first_all le]; exact xs)
      apply first_unique
      · exact insert_subset (mem_erase.mpr ⟨xv,xs⟩) (erase_subset_erase v sub)
      · rw [card_insert_of_notMem (fun m => notin (mem_erase.mp m).2),
          card_erase_of_mem old, card_erase_of_mem present]
        omega
      · intro a ha y hy no
        obtain ⟨yv,ys⟩ := mem_erase.mp hy
        have yn : y ∉ first d s := fun m => no (mem_insert_of_mem (mem_erase.mpr ⟨yv,m⟩))
        rcases mem_insert.mp ha with rfl | b
        · exact lt_of_le_of_ne (min'_le _ _ (mem_sdiff.mpr ⟨ys,yn⟩))
            (fun eq => no (mem_insert.mpr (.inl eq.symm)))
        · exact earlier (mem_erase.mp b).2 ys yn
    next h =>
      have eq : first d s = s := Subset.antisymm sub
        (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp h))
      rw [eq]
      apply Eq.symm
      apply first_all
      rw [eq] at size
      rw [card_erase_of_mem present]
      omega
  next notin =>
    apply first_unique
    · exact fun x m => mem_erase.mpr ⟨by rintro rfl; contradiction,sub m⟩
    · by_cases mem : v ∈ s
      · have gt : d < s.card := lt_of_not_ge fun le =>
          notin (by rw [first_all le]; exact mem)
        rw [card_erase_of_mem mem]; omega
      · rw [erase_eq_of_notMem mem]; exact size
    · exact fun _ hx _ hy no => earlier hx (mem_erase.mp hy).2 no

end DynamicSpanners
