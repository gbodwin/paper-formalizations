import VFTEmulators.ScanFold
namespace VFTEmulators.Gadget
open Finset N FilterFan
open scoped Classical ENNReal
noncomputable section
variable {m p d b : ℕ} (J : Net m) (R : Finset (Coin (N m p)))

theorem idxIncreasing {D : Type} [DecidableEq D] {l : List D} (n : l.Nodup) :
    l.Pairwise fun a b => l.idxOf a < l.idxOf b := by
  rw [List.pairwise_iff_get]
  intro i j h
  simp only [List.get_eq_getElem,n.idxOf_getElem];exact h

def queue (p : ℕ) := (input J p).toList.mergeSort fun a b => decide (rank J a ≤ rank J b)
theorem seqMem {e : Sym2 (N m p)} : e ∈ queue J p ↔ e ∈ input J p :=
  List.mem_mergeSort.trans mem_toList
theorem seqOrder : (queue J p).Pairwise fun a b => rank J a < rank J b := by
  have nd : (queue J p).Pairwise (· ≠ ·) :=
    (List.mergeSort_perm ..).nodup_iff.mpr (nodup_toList _)
  have le : (queue J p).Pairwise fun a b => rank J a ≤ rank J b := by
    simpa only [decide_eq_true_eq,queue] using List.pairwise_mergeSort
      (le := fun a b : Sym2 (N m p) => decide (rank J a ≤ rank J b))
      (by simp;exact fun _ _ _ => le_trans) (by simp;exact fun _ _ => le_total ..)
      (input J p).toList
  exact (le.and nd).imp fun h => h.1.lt_of_ne fun e => h.2 (unique J e)
theorem permitted : (queue J p).Pairwise fun a b => W J a ≤ W J b :=
  (seqOrder J).imp_of_mem fun ha hb le =>
    weightOrder J ((seqMem J).mp ha) ((seqMem J).mp hb) le.le

variable (b : ℕ) (c : PathCoins (N m p) d)
theorem wrapper (big : 3*m+6 < b) :
    let l := schedule (input J p) (W J)
    agree (algorithm2 (input J p) (W J) 3 3 b d c)
      (mix (draws (fun e => l.idxOf e) c) (run J b c l).1.toFinset) := by
  obtain ⟨_,n,g⟩ := VFTEmulators.ordered (input J p) (W J)
  exact reconstruct J b c big _ _ (idxIncreasing n) (fun e h => (g e).mp (List.mem_toFinset.mp h))

theorem gap {D : Type} [DecidableEq D] [Fintype D] {G H : Graph D} (a : agree G H)
    (W : Weight D) (F : Finset D) (i j : D) : dist G W F i j = dist H W F i j := by
  have one {B C : Graph D} (h : agree B C) : dist C W F i j ≤ dist B W F i j := by
    apply le_dist
    intro x p
    apply dist_le
    induction p with
    | nil n => exact .nil n
    | cons n e _ ih => exact .cons n ⟨e.1,(h _ _ e.1).mp e.2⟩ ih
  exact le_antisymm (one (fun _ _ n => (a _ _ n).symm)) (one a)

theorem sameTest {X Y : Graph (N m p)} (h : agree X Y) (e : Sym2 (N m p)) (F : Finset (N m p)) :
    forces (input J p) X (undirected (W J)) 3 (2*3-1) (orientation e).1 (orientation e).2 F ↔
    forces (input J p) Y (costW J) 3 5 (orientation e).1 (orientation e).2 F := by
  unfold forces cost
  rw [gap h];rfl

end
end VFTEmulators.Gadget
