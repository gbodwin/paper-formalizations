import VFTEmulators.ScanOrder
namespace VFTEmulators.Gadget
open Finset N FilterFan
open scoped Classical ENNReal
noncomputable section
variable {m p d b : ℕ} (J : Net m) (R : Finset (Coin (N m p)))

def initial (l : List (Sym2 (N m p))) : Prop :=
  (l.Pairwise fun a b => rank J a < rank J b) ∧ l.toFinset ⊆ input J p ∧
  ∀ e ∈ l, ∀ g ∈ input J p, rank J g < rank J e → g ∈ l
theorem queueInitial : initial J (queue J p) :=
  ⟨seqOrder J,fun _ h => (seqMem J).mp (List.mem_toFinset.mp h),
    fun _ _ _ h _ => (seqMem J).mpr h⟩
def front (p : ℕ) (e : Sym2 (N m p)) := (queue J p).filter fun a => rank J a < rank J e
theorem earlierMem {e g : Sym2 (N m p)} :
    g ∈ front J p e ↔ g ∈ input J p ∧ rank J g < rank J e := by
  rw [front,List.mem_filter,seqMem,decide_eq_true_eq]
theorem firstPart (e : Sym2 (N m p)) : initial J (front J p e) := by
  refine ⟨(seqOrder J).filter _,fun _ h => ((earlierMem J).mp (List.mem_toFinset.mp h)).1,?_⟩
  exact fun _ h _ g lt => (earlierMem J).mpr ⟨g,lt.trans ((earlierMem J).mp h).2⟩
theorem shorten {l : List (Sym2 (N m p))} {e : Sym2 (N m p)} (ok : initial J (l ++ [e])) :
    initial J l ∧ e ∈ input J p ∧ l = front J p e := by
  obtain ⟨ord,g,h⟩ := ok
  obtain ⟨left,_,z⟩ := List.pairwise_append.mp ord
  have sub : l.toFinset ⊆ input J p := fun _ a =>
    g (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp a)))
  have same (a : Sym2 (N m p)) : a ∈ l ↔ a ∈ front J p e := by
    rw [earlierMem]
    refine ⟨fun f => ⟨sub (List.mem_toFinset.mpr f),z a f e (by simp)⟩,?_⟩
    rintro ⟨k,lt⟩
    have t1 := h e (by simp) a k lt
    simp at t1;exact t1.resolve_right fun eq => lt.ne (congrArg _ eq)
  have eq : l = front J p e := by
    have g1 := (firstPart J e).1
    exact List.Perm.eq_of_pairwise (fun _ _ _ _ x1 x2 => (x1.asymm x2).elim)
      left g1 ((List.perm_ext_iff_of_nodup
      (left.imp fun l1 eq => l1.ne (congrArg _ eq))
      (g1.imp fun l1 eq => l1.ne (congrArg _ eq))).mpr same)
  exact ⟨eq.symm ▸ firstPart J e,g (by simp),eq⟩

variable (c : PathCoins (N m p) d)
def picked := (potential J p).filter (winsAt (rank J) c)
theorem restrictPrior (e : Sym2 (N m p)) (h : e ∈ input J p) :
    mix (draws (rank J) c) (prior J (picked J c) e) = H J (picked J c) e := by
  let S := prior J (picked J c) e
  have eq : (draws (rank J) c).filter (fun q => legs q ⊆ S) =
      (picked J c).filter (fun q => legs q ⊆ S) := by
    ext q
    rw [mem_filter,mem_filter]
    have step (l : legs q ⊆ S) := ((offered J (picked J c) q e h).mp l).1
    simp only [draws,picked,mem_filter,mem_univ,true_and]
    exact ⟨fun g => ⟨⟨step g.2,g.1⟩,g.2⟩,fun g => ⟨g.1.2,g.2⟩⟩
  unfold H mix;dsimp only [S] at eq; rw [eq]
end
end VFTEmulators.Gadget
