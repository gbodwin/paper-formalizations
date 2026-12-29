import Freeze.Barrier
noncomputable section
namespace PolynomialVFT.Freeze.Stars
open SimpleGraph Finset VFTSpanners
attribute [local instance] Classical.propDecidable
variable {r : ℕ} {A h : ℝ}

theorem warm (a : Scale r A h) (l : List (Sym2 (V r))) (hn : l.Nodup)
    (hs : l.toFinset ⊆ stage 0) :
    run (test (cost A h) 3) l = l.toFinset := by
  induction l with
  | nil => simp [run]
  | cons e l ih =>
    obtain ⟨hne,hn⟩ := List.nodup_cons.mp hn
    rw [List.toFinset_cons] at hs
    obtain ⟨he,hl⟩ := insert_subset_iff.mp hs
    rw [run,ih hn hl,List.toFinset_cons]
    rcases mem.mp he with ⟨s,p,rfl⟩|⟨i,hi,_⟩
    · rw [ite_eq_left (start a hl s p (by simpa using hne))]
    omega

def stream (r : ℕ) (A h : ℝ) : ℕ → List (Sym2 (V r))
  | 0 => greedyInput (edgeGraph (stage 0)) (cost A h)
  | j+1 => if hj : j < r then bridge ⟨j,hj⟩ :: stream r A h j else stream r A h j

def valid (A h : ℝ) (l : List (Sym2 (V r))) :=
  l.Nodup ∧ l.Pairwise (fun e d => cost A h d ≤ cost A h e) ∧
    ∀ e ∈ l, ¬ e.IsDiag

theorem cheaper (a : Scale r A h) (i : Fin r) {e : Sym2 (V r)} (he : e ∈ stage i.val) :
    cost A h e < cost A h (bridge i) := by
  rw [cross]
  rcases mem.mp he with ⟨s,p,rfl⟩ | ⟨j,hj,rfl⟩
  · rw [ray]
    exact (span a p).2.trans_le (le_add_of_nonneg_right (by positivity))
  rw [cross]
  exact add_lt_add_right (by exact_mod_cast hj) _

theorem step (A h : ℝ) (i : Fin r) :
    stream r A h (i.val+1) = bridge i :: stream r A h i.val := by
  rw [stream,dite_eq_left i.isLt]

theorem trajectory (a : Scale r A h) (j : ℕ) (hj : j ≤ r) :
    let l := stream r A h j
    valid A h l ∧ l.toFinset = stage j ∧ run (test (cost A h) 3) l = stage j := by
  induction j with
  | zero =>
    let G : SimpleGraph (V r) := edgeGraph (stage 0)
    have hg : G.edgeFinset = stage 0 := by
      ext e
      rw [mem_edgeFinset,show G = edgeGraph (stage 0) from rfl,mem_edgeGraph]
      exact ⟨fun h => h.1,fun h => ⟨h,nodiag h⟩⟩
    have hp := greedyInput_perm G (cost A h)
    have hd := hp.nodup_iff.mpr G.edgeFinset.nodup_toList
    have ht : (greedyInput G (cost A h)).toFinset = stage 0 := by
      ext e
      rw [List.mem_toFinset,hp.mem_iff,mem_toList,hg]
    rw [stream]
    exact ⟨⟨hd,greedyInput_sorted G (cost A h),fun e he =>
      nodiag (j:=0) (ht ▸ List.mem_toFinset.mpr he)⟩,ht,(warm a _ hd ht.subset).trans ht⟩
  | succ j ih =>
    let i : Fin r := ⟨j,hj⟩
    obtain ⟨⟨hn,hs,_⟩,ht,hu⟩ := ih (by omega)
    have hh : ∀ e ∈ stream r A h j, cost A h e < cost A h (bridge i) :=
      fun e he => cheaper a i (ht ▸ List.mem_toFinset.mpr he)
    have hN : bridge i ∉ stream r A h j := fun h => (hh _ h).false
    rw [step A h i]
    have eq : (bridge i :: stream r A h j).toFinset = stage (j+1) := by
      rw [List.toFinset_cons,ht,next i]
    refine ⟨⟨List.nodup_cons.mpr ⟨hN,hn⟩,List.pairwise_cons.mpr
      ⟨fun e he => (hh e he).le,hs⟩,fun e he => nodiag (j:=j+1)
      (eq ▸ List.mem_toFinset.mpr he)⟩,eq,?_⟩
    rw [run,hu,ite_eq_left (close a i),next i]

end PolynomialVFT.Freeze.Stars
