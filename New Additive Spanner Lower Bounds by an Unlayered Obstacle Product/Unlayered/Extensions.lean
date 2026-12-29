import Unlayered.Mass

namespace Unlayered.Product.Config
open Grid SimpleGraph Finset
open scoped Classical
noncomputable section
variable (C : Config)

def link (a : C.Demand) (i j : ℕ) := s(C.slot a i j,C.slot a i (j+1))
def chain (a : C.Demand) (i : ℕ) := (range (C.m+1)).image (C.link a i)
def part (a : C.Demand) (i : ℕ) := C.block a i ∪ C.chain a i
def route (a : C.Demand) := (range (len C.ho a)).biUnion (C.part a)

theorem slot_inj {a : C.Demand} {i j k : ℕ} (hi : i < len C.ho a)
    (hj : j ≤ C.m+1) (hk : k ≤ C.m+1) (h : C.slot a i j = C.slot a i k) : j = k := by
  have hn : C.stop a i ≠ C.port a (i+1) :=
    fun he => C.loc_ne hi (Prod.mk.inj (Sum.inl.inj he)).1
  cases j <;> cases k
  · rfl
  · simp only [slot] at h
    split at h
    · simp [stop,inside] at h
    · exact (hn h).elim
  · simp only [slot] at h
    split at h
    · simp [stop,inside] at h
    · exact (hn h.symm).elim
  · simp only [slot] at h
    split at h <;> split at h
    · exact congrArg Nat.succ (congrArg Fin.val (Prod.mk.inj (Sum.inr.inj h)).2)
    · simp [port,inside] at h
    · simp [port,inside] at h
    · omega

theorem interior (hm : 0 < C.m) {a : C.Demand} {i : ℕ} {e : Sym2 C.Node}
    (h : e ∈ C.chain a i) : ∃ k : Fin C.m, Sum.inr ((C.loc a i,a.2),k) ∈ e := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  have := mem_range.mp hj
  cases j with
  | zero =>
    refine ⟨⟨0,hm⟩,Sym2.mem_iff.mpr (.inr ?_)⟩
    rw [slot,dite_eq_left hm]
  | succ j =>
    have hj' : j < C.m := by omega
    refine ⟨⟨j,hj'⟩,Sym2.mem_iff.mpr (.inl ?_)⟩
    rw [slot,dite_eq_left hj']

theorem named {a : C.Demand} {o : C.O} {v : ↥C.outer} {i : ℕ}
    {k : Fin C.m} {e : Sym2 C.Node} (h : e ∈ C.chain a i)
    (hh : Sum.inr ((o,v),k) ∈ e) : o = C.loc a i ∧ v = a.2 := by
  have aux (j : ℕ) (he : Sum.inr ((o,v),k) = C.slot a i j) : o = C.loc a i ∧ v = a.2 := by
    cases j with
    | zero => simp [slot,stop,inside] at he
    | succ j =>
      rw [slot] at he
      split at he
      · exact Prod.mk.inj (Prod.mk.inj (Sum.inr.inj he)).1
      · simp [port,inside] at he
  obtain ⟨j,_,rfl⟩ := mem_image.mp h
  exact (Sym2.mem_iff.mp hh).elim (aux j) (aux (j+1))

theorem separate (hm : 0 < C.m) (a b : C.Demand) (i k : ℕ) :
    Disjoint (C.block a i) (C.chain b k) := by
  apply Finset.disjoint_left.mpr
  intro e he h
  obtain ⟨j,_,rfl⟩ := mem_image.mp he
  obtain ⟨l,hl⟩ := C.interior hm h
  simp [localEdge,localPoint,inside,Sym2.mem_iff] at hl

theorem chain_common (hm : 0 < C.m) {a b : C.Demand} {i j : ℕ}
    (hi : i < len C.ho a) (hj : j < len C.ho b)
    {e : Sym2 C.Node} (ha : e ∈ C.chain a i) (hb : e ∈ C.chain b j) : a = b ∧ i = j := by
  obtain ⟨_,hk⟩ := C.interior hm ha
  obtain ⟨hl,hv⟩ := C.named hb hk
  exact C.recover hi hj hl (congrArg C.plug hv)

theorem part_common (hm : 0 < C.m) {a b : C.Demand} {i j : ℕ}
    (hi : i < len C.ho a) (hj : j < len C.ho b)
    {e : Sym2 C.Node} (ha : e ∈ C.part a i) (hb : e ∈ C.part b j) : a = b ∧ i = j := by
  rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
  · exact C.common hi hj ha hb
  · exact (Finset.disjoint_left.mp (C.separate hm a b i j) ha hb).elim
  · exact (Finset.disjoint_left.mp (C.separate hm b a j i) hb ha).elim
  · exact C.chain_common hm hi hj ha hb

theorem disjoint_routes (hm : 0 < C.m) :
    ((univ : Finset C.Demand) : Set C.Demand).PairwiseDisjoint C.route := by
  intro a _ b _ hne
  apply Finset.disjoint_left.mpr
  intro e ha hb
  obtain ⟨i,hi,ha⟩ := mem_biUnion.mp ha
  obtain ⟨j,hj,hb⟩ := mem_biUnion.mp hb
  exact hne (C.part_common hm (mem_range.mp hi) (mem_range.mp hj) ha hb).1

theorem chain_card {a : C.Demand} {i : ℕ} (hi : i < len C.ho a) :
    (C.chain a i).card = C.m+1 := by
  rw [chain,card_image_iff.mpr,card_range]
  intro j hj k hk he
  have := mem_range.mp hj
  have := mem_range.mp hk
  rcases Sym2.eq_iff.mp he with ⟨hl,_⟩|⟨hl,hr⟩
  · exact C.slot_inj hi (by omega) (by omega) hl
  · have := C.slot_inj hi (by omega) (by omega) hl
    have := C.slot_inj hi (by omega) (by omega) hr
    omega

theorem full_card (hm : 0 < C.m) (a : C.Demand) :
    (C.route a).card = len C.ho a * (len C.hi (C.label a) + (C.m+1)) := by
  have hd : (range (len C.ho a) : Set ℕ).PairwiseDisjoint (C.part a) := by
    intro i hi j hj hne
    exact Finset.disjoint_left.mpr fun _ ha hb => hne
      (C.part_common hm (mem_range.mp hi) (mem_range.mp hj) ha hb).2
  have hc (i : ℕ) (hi : i ∈ range (len C.ho a)) :
      (C.part a i).card = len C.hi (C.label a) + (C.m+1) := by
    rw [part,card_union_of_disjoint (C.separate hm a a i i),C.block_card a (mem_range.mp hi),
      C.chain_card (mem_range.mp hi)]
  rw [route,card_biUnion hd,sum_const_nat hc,card_range]

end
end Unlayered.Product.Config
