import VFTEmulators.ScanViolation
namespace VFTEmulators.Gadget
open Finset N FilterFan
open scoped Classical ENNReal
noncomputable section
variable {m p d b : ℕ} (J : Net m) (R : Finset (Coin (N m p)))

theorem actualPrefix {e : Sym2 (N m p)} (h : e ∈ input J p) :
    ∃ l, queue J p = front J p e ++ e :: l := by
  obtain ⟨a,l,eq⟩ := List.mem_iff_append.mp ((seqMem J).mpr h)
  have g := seqOrder (p := p) J
  rw [eq] at g
  obtain ⟨_,b1,d1⟩ := List.pairwise_append.mp g
  have first1 : a.filter (fun i => decide (rank J i < rank J e)) = a :=
    List.filter_eq_self.mpr fun i hi => decide_eq_true (d1 i hi e (by simp))
  have end1 : (e :: l).filter (fun i => decide (rank J i < rank J e)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i hi d
    rcases List.mem_cons.mp hi with rfl|t1
    · exact lt_irrefl _ (of_decide_eq_true d)
    exact ((List.pairwise_cons.mp b1).1 i t1).asymm (of_decide_eq_true d)
  exact ⟨l,by rw [front,eq,List.filter_append,first1,end1,List.append_nil]⟩
theorem terminal (m p : ℕ) (J : Net m) :
    queue J p = front J p (last m p) ++ [last m p] := by
  have memLast : last m p ∈ input J p := (mem J _ _).mpr (by change 0 < 8;decide)
  obtain ⟨l,eq⟩ := actualPrefix J memLast
  have z : l = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i hi
    have q : i ∈ queue J p := by rw [eq];simp [hi]
    have ord := seqOrder (p := p) J
    rw [eq] at ord
    exact (endOrder J ((seqMem J).mp q)).not_gt
      ((List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1 i hi)
  rw [eq,z]

def trimDiag {D : Type} (G : Graph D) := G.filter fun e => ¬ e.IsDiag
theorem exactGraph {D : Type} [DecidableEq D] [Fintype D] {G H : Graph D} (a : agree G H)
    (clean : ∀ i, s(i,i) ∉ G) : G = trimDiag H := by
  ext e
  induction e using Sym2.ind with
  | _ i j =>
    by_cases eq : i = j
    · subst j;simp [trimDiag,clean]
    simp [trimDiag,eq,a i j eq]

variable (b : ℕ) (c : PathCoins (N m p) d)
theorem loopFree {l : List (Sym2 (N m p))} (sub : l.toFinset ⊆ input J p) (i : N m p) :
    s(i,i) ∉ (run J b c l).2 := by
  induction l using List.reverseRecOn with
  | nil => exact notMem_empty _
  | append_singleton l e ih =>
    have n := ih (fun _ h => sub (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp h))))
    rw [evolve]
    split
    · intro g
      rcases mem_union.mp g with a|a
      · have eq := (mem_insert.mp a).resolve_right n
        exact simple J i i (by rw [eq];exact sub (by simp)) rfl
      obtain ⟨q,h,eq⟩ := mem_image.mp a
      have ne := (mem_filter.mp h).2.1
      rcases Sym2.eq_iff.mp eq with m|m <;> exact ne (m.1.trans m.2.symm)
    exact n

end
end VFTEmulators.Gadget
