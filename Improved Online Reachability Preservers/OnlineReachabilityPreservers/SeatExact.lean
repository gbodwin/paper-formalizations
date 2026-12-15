import OnlineReachabilityPreservers.SeatBound

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Seat
open Finset
variable {I : Type*} [DecidableEq I] {r : I → I → Prop} {s c u : Finset I} {k : ℕ}

theorem extend (ok : Free r u) {i} (off : ¬r i i)
    (inward : ∀ j ∈ u, ¬r j i) (outward : ∀ j ∈ u, ¬r i j) :
    Free r (insert i u) := by
  intro j mj t mt
  rcases mem_insert.mp mj with rfl|hj <;> rcases mem_insert.mp mt with rfl|ht
  · exact off
  · exact outward _ ht
  · exact inward _ hj
  exact ok _ hj _ ht

/-- The maximum number of compatible positions and the largest cost
of a disjoint packing sum to the size of the column. -/
theorem exact_cost (s : Finset I) (f : Single r s) (off : ∀ i ∈ s, ¬r i i) :
    ∃ u ⊆ s, Free r u ∧ ∃ k, Pack r s k ∧ u.card + k = s.card := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
  rcases s.eq_empty_or_nonempty with rfl | ne
  · exact ⟨∅,Subset.rfl,by simp [Free],0,.stop _,by simp⟩
  by_cases all : ∀ i ∈ s, ∃ j ∈ s, r j i
  · have closed : Closed r s := ⟨ne,all⟩
    obtain ⟨c,sub,ring⟩ := closed.ring
    obtain ⟨i,hi⟩ := ring.1.1
    have si := sub hi
    have lt : s \ c ⊂ s := ⟨sdiff_subset,fun h => (mem_sdiff.mp (h si)).2 hi⟩
    have er : c.erase i ⊂ s := ⟨(erase_subset i c).trans sub,
      fun h => notMem_erase i c (h si)⟩
    obtain ⟨a,sa,oa,k,pk,eq⟩ := ih (s \ c) lt (f.mono lt.1) (fun j hj => off j (lt.1 hj))
    obtain ⟨b,sb,ob,l,pl,cnt⟩ := ih _ er (f.mono er.1) (fun j hj => off j (er.1 hj))
    have paid := pl.pairs (fun t ht => ring.2 t
      (Finset.ssubset_of_subset_of_ssubset ht (erase_ssubset hi)))
    have bc := sb.trans (erase_subset i c)
    have small := Tile.loss (.inr ring) (f.mono sub) bc ob
    have cross := fun {x y} (hx : x ∈ s) (hy : y ∈ s) (edge : r x y) =>
      closed.separate f sub ring.1 hx hy edge
    have ok : Free r (a ∪ b) := by
      intro x mx y my e
      rcases mem_union.mp mx with x1|x2 <;> rcases mem_union.mp my with y1|y2
      · exact oa x x1 y y1 e
      · exact (mem_sdiff.mp (sa x1)).2
          ((cross (lt.1 (sa x1)) (sub (bc y2)) e).mpr (bc y2))
      · exact (mem_sdiff.mp (sa y1)).2
          ((cross (sub (bc x2)) (lt.1 (sa y1)) e).mp (bc x2))
      exact ob x x2 y y2 e
    have dis : Disjoint a b := disjoint_left.mpr fun _ x y => (mem_sdiff.mp (sa x)).2 (bc y)
    refine ⟨a ∪ b,union_subset (sa.trans lt.1) (bc.trans sub),ok,_,
      .step sub (.inr ring) pk,?_⟩
    rw [card_union_of_disjoint dis]
    rw [card_sdiff_of_subset sub] at eq
    rw [card_erase_of_mem hi] at cnt paid
    have := card_le_card sub
    have := card_pos.mpr ring.1.1
    omega
  push Not at all
  obtain ⟨i,hi,leaf⟩ := all
  by_cases out : ∃ j ∈ s, r i j
  · obtain ⟨j,hj,e⟩ := out
    have ne : i ≠ j := by rintro rfl; exact off i hi e
    let c : Finset I := {i,j}
    have sub : c ⊆ s := insert_subset hi (singleton_subset_iff.mpr hj)
    have lt : s \ c ⊂ s :=
      ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hi)).2 (by simp [c])⟩
    obtain ⟨a,sa,oa,k,pk,eq⟩ := ih _ lt (f.mono lt.1) (fun x hx => off x (lt.1 hx))
    have miss (x) (m : x ∈ a) : x ∉ c := (mem_sdiff.mp (sa m)).2
    have ia : i ∉ a := fun m => miss _ m (by simp [c])
    have safe := extend oa (off i hi) (fun x hx => leaf x (lt.1 (sa hx)))
      (fun x hx rix => miss x hx (by rw [f _ hi _ (lt.1 (sa hx)) _ hj rix e]; simp [c]))
    refine ⟨insert i a,insert_subset hi (sa.trans lt.1),safe,_,
      .step sub (.inl ⟨i,j,ne,e,rfl⟩) pk,?_⟩
    rw [card_insert_of_notMem ia]
    rw [card_sdiff_of_subset sub] at eq
    have : c.card = 2 := by simp [c,ne]
    have := card_le_card sub
    omega
  have lt := erase_ssubset hi
  obtain ⟨a,sa,oa,k,pk,eq⟩ := ih _ lt (f.mono lt.1) (fun x hx => off x (lt.1 hx))
  have safe := extend oa (off i hi) (fun x hx => leaf x (lt.1 (sa hx)))
    (fun x hx rix => out ⟨x,lt.1 (sa hx),rix⟩)
  refine ⟨insert i a,insert_subset hi (sa.trans lt.1),safe,k,pk.mono lt.1,?_⟩
  rw [card_insert_of_notMem (fun h => notMem_erase i s (sa h))]
  rw [card_erase_of_mem hi] at eq
  have := card_pos.mpr ne
  omega

end OnlineReachabilityPreservers.Seat
