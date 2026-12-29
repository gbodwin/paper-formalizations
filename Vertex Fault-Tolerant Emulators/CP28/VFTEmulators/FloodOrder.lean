import VFTEmulators.FloodFold
namespace VFTEmulators.Overflow
open Finset
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 800000
open Node
variable {c : Spec}
local notation "ff" => c.f
open VFTEmulators.Gadget (Coin mix draws agree bonus legs)
def queue (c : Spec) := (input c).toList.mergeSort fun a b => decide (rank a ≤ rank b)
theorem seqMem {e : Sym2 (Node c)} : e ∈ queue c ↔ e ∈ input c :=
  List.mem_mergeSort.trans mem_toList
theorem seqOrder {c : Spec} : (queue c).Pairwise fun a b => rank a < rank b := by
  have nd : (queue c).Pairwise (· ≠ ·) :=
    (List.mergeSort_perm ..).nodup_iff.mpr (nodup_toList _)
  have le : (queue c).Pairwise fun a b => rank a ≤ rank b := by
    simpa only [decide_eq_true_eq,queue] using List.pairwise_mergeSort
      (le := fun a b : Sym2 (Node c) => decide (rank a ≤ rank b))
      (by simp;exact fun _ _ _ => le_trans) (by simp;exact fun _ _ => le_total ..)
      (input c).toList
  exact (le.and nd).imp fun h => h.1.lt_of_ne fun e => h.2 (unique e)

theorem permitted : (queue c).Pairwise fun a b => W a ≤ W b := by
  have ord : (queue c).Pairwise fun a b => rank a < rank b := seqOrder
  apply ord.imp
  intro a b lt
  have le := monotone lt.le
  unfold W price
  have e1 : (33/32 : ℝ≥0∞)*32=33 := ENNReal.div_mul_cancel (by norm_num) (by norm_num)
  have e2 : (17/16 : ℝ≥0∞)*32=34 := by
    rw [show (32 : ℝ≥0∞) = 16+16 by norm_num,mul_add,ENNReal.div_mul_cancel (by norm_num) (by norm_num)];norm_num
  split_ifs <;> first | exact le_rfl | omega |
    (by_contra! bad; have q := mul_le_mul' bad.le (le_refl (32 : ℝ≥0∞));norm_num [e1,e2] at q)
theorem sameTest {X Y : Graph (Node c)} (h : agree X Y) (e : Sym2 (Node c)) (F : Finset (Node c)) :
    forces (input c) X (undirected W) ff (2*3-1) (orientation e).1 (orientation e).2 F ↔
    forces (input c) Y costW ff 5 (orientation e).1 (orientation e).2 F := by
  unfold forces cost
  rw [Gadget.gap h];rfl
def initial (l : List (Sym2 (Node c))) : Prop :=
  (l.Pairwise fun a b => rank a < rank b) ∧ l.toFinset ⊆ input c ∧
  ∀ e ∈ l, ∀ g ∈ input c, rank g < rank e → g ∈ l
theorem queueInitial : initial (queue c) :=
  ⟨seqOrder,fun _ h => (seqMem ).mp (List.mem_toFinset.mp h),
    fun _ _ _ h _ => (seqMem ).mpr h⟩
def front (e : Sym2 (Node c)) := (queue c).filter fun a => rank a < rank e
theorem earlierMem {e g : Sym2 (Node c)} :
    g ∈ front e ↔ g ∈ input c ∧ rank g < rank e := by
  rw [front,List.mem_filter,seqMem,decide_eq_true_eq]
theorem firstPart (e : Sym2 (Node c)) : initial (front e) := by
  refine ⟨(seqOrder ).filter _,fun _ h => ((earlierMem ).mp (List.mem_toFinset.mp h)).1,?_⟩
  exact fun _ h _ g lt => (earlierMem ).mpr ⟨g,lt.trans ((earlierMem ).mp h).2⟩
theorem shorten {l : List (Sym2 (Node c))} {e : Sym2 (Node c)} (ok : initial (l ++ [e])) :
    initial l ∧ e ∈ input c ∧ l = front e := by
  obtain ⟨ord,g,h⟩ := ok
  obtain ⟨left,_,z⟩ := List.pairwise_append.mp ord
  have sub : l.toFinset ⊆ input c := fun _ a =>
    g (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp a)))
  have same (a : Sym2 (Node c)) : a ∈ l ↔ a ∈ front e := by
    rw [earlierMem]
    refine ⟨fun f => ⟨sub (List.mem_toFinset.mpr f),z a f e (by simp)⟩,?_⟩
    rintro ⟨k,lt⟩
    have t1 := h e (by simp) a k lt
    simp at t1;exact t1.resolve_right fun eq => lt.ne (congrArg _ eq)
  have eq : l = front e := by
    have g1 := (firstPart e).1
    exact List.Perm.eq_of_pairwise (fun _ _ _ _ x1 x2 => (x1.asymm x2).elim)
      left g1 ((List.perm_ext_iff_of_nodup
      (left.imp fun l1 eq => l1.ne (congrArg _ eq))
      (g1.imp fun l1 eq => l1.ne (congrArg _ eq))).mpr same)
  exact ⟨eq.symm ▸ firstPart e,g (by simp),eq⟩


end
end VFTEmulators.Overflow
