import OnlineReachabilityPreservers.RankWindowRepair
import OnlineReachabilityPreservers.RankWindowBound

/-! Record the source position and piece number of each retained vertex.
Pieces may be arbitrary disjoint sublists and may interleave. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.WindowStrip
open Finset RankWindows
open scoped Classical
variable {n q L : ℕ} {row : List (Fin n)}

structure Parts (row : List (Fin n)) (q L : ℕ) where
  m : ℕ
  simple : row.Nodup
  lists : Fin q → List (Fin n)
  sub : ∀ i, (lists i).Sublist row
  apart : ∀ ⦃i j x⦄, i ≠ j → x ∈ lists i → x ∈ lists j → False
  short : ∀ i, (lists i).length ≤ L

namespace Parts
variable (p : Parts row q L)

noncomputable def part (i : Fin q) : Finset Cell :=
  (p.lists i).toFinset.image (fun x => (row.idxOf x,i.val))

noncomputable def cells : Finset Cell := univ.biUnion p.part
noncomputable def tail : Finset Cell := p.cells.filter fun a => p.m ≤ a.1

theorem member {a : Cell} : a ∈ p.cells ↔ ∃ i, ∃ x ∈ p.lists i, (row.idxOf x,i.val) = a := by
  simp [cells,part]

theorem label {a : Cell} (h : a ∈ p.cells) : a.2 < q := by
  obtain ⟨i,_,_,rfl⟩ := p.member.mp h
  exact i.isLt

theorem fit {a : Cell} (h : a ∈ p.cells) : a.1 < row.length := by
  obtain ⟨i,x,hx,rfl⟩ := p.member.mp h
  exact List.idxOf_lt_length_of_mem ((p.sub i).subset hx)

theorem unique {a b : Cell} (h : a ∈ p.cells) (k : b ∈ p.cells) (eq : a.1 = b.1) : a = b := by
  obtain ⟨i,x,hx,rfl⟩ := p.member.mp h
  obtain ⟨j,y,hy,rfl⟩ := p.member.mp k
  have e : x = y := (List.idxOf_inj ((p.sub i).subset hx)).mp eq
  subst y
  have ij : i = j := Classical.byContradiction fun ne => p.apart ne hx hy
  rw [ij]

theorem size (i : Fin q) : (p.part i).card = (p.lists i).length := by
  have inj : Set.InjOn (fun x : Fin n => (row.idxOf x,i.val)) ↑(p.lists i).toFinset :=
    fun _ hx _ _ eq => (List.idxOf_inj ((p.sub i).subset (List.mem_toFinset.mp hx))).mp
      (congrArg Prod.fst eq)
  exact (card_image_of_injOn inj).trans
    (List.toFinset_card_of_nodup ((p.sub i).nodup p.simple))

theorem cap (j : ℕ) : (p.tail.filter fun a => a.2 = j).card ≤ L := by
  by_cases small : j < q
  · let i : Fin q := ⟨j,small⟩
    apply le_trans _ ((p.size i).le.trans (p.short i))
    apply card_le_card
    intro a h
    obtain ⟨ha,eq⟩ := mem_filter.mp h
    obtain ⟨k,x,hx,rfl⟩ := p.member.mp (mem_filter.mp ha).1
    have e : k = i := Fin.ext eq
    subst k
    exact mem_image.mpr ⟨x,List.mem_toFinset.mpr hx,rfl⟩
  have empty : (p.tail.filter fun a => a.2 = j) = ∅ := eq_empty_of_forall_notMem (by
    intro a ha
    obtain ⟨on,eq⟩ := mem_filter.mp ha
    exact small (eq ▸ p.label (mem_filter.mp on).1))
  rw [empty,card_empty]
  exact Nat.zero_le _

theorem total : (∑ i, (p.lists i).length) ≤ p.tail.card + p.m := by
  have sep : Set.PairwiseDisjoint (↑(univ : Finset (Fin q))) p.part := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro a hi hj
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    obtain ⟨y,_,eq⟩ := mem_image.mp hj
    exact ne (Fin.ext (congrArg Prod.snd eq.symm))
  have size : p.cells.card = ∑ i, (p.lists i).length := by
    rw [cells,card_biUnion sep]
    exact sum_congr rfl fun i _ => p.size i
  have low : (p.cells.filter fun a => ¬ p.m ≤ a.1).card ≤ p.m := by
    apply le_trans _ (card_range p.m).le
    apply card_le_card_of_injOn Prod.fst
    · exact fun a h => mem_range.mpr (lt_of_not_ge (mem_filter.mp h).2)
    exact fun a h b k => p.unique (mem_filter.mp h).1 (mem_filter.mp k).1
  rw [← size,← card_filter_add_card_filter_not (fun a => p.m ≤ a.1)]
  exact Nat.add_le_add_left low _

end Parts
end OnlineReachabilityPreservers.WindowStrip
