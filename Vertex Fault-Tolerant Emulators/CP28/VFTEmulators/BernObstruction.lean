import VFTEmulators.BernCut
namespace VFTEmulators.Bern
open Finset
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 600000

variable {s : Shape}
local notation "V" => Pt s

abbrev test (s : Shape) := success (graph s) kept (faults s) (core false) (core true)
theorem adjacent (s : Shape) : Adj (graph s) (core false) (core true) := by
  exact ⟨by simp [core],(mem ..).mpr (mem_insert_self ..)⟩
theorem necessary (A : Graph V) (ok : test s A) : ¬Disjoint A (cross s) := by
  intro dis
  have near : dist (graph s) unitW (faults s) (core false) (core true) ≤ 1 :=
    edge unitW (live _ _) (live _ _) (adjacent s)
  have fin : cost (graph s) (output kept A) unitW (faults s) (core false) (core true) < ⊤ :=
    lt_of_le_of_lt (le_trans ok (add_le_add near le_rfl)) (by norm_num)
  obtain ⟨n,_,r⟩ := attained (fun _ _ _ => repriced_nat) fin
  have m := trapped dis r (ENNReal.natCast_lt_top _) (mem_insert_self ..)
  exact apart m (mem_insert_self ..)
theorem low {p : ℝ} (hp : 0 ≤ p) (lp : p ≤ 1) :
    prob (coins V) p (test s) ≤ ((s.t : ℝ)+1)^2*p := by
  apply (hitBound hp lp (offered s) necessary).trans
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast sizeCross s) hp

theorem alternative (hd : 2 ≤ s.d) :
    ∃ N : V → Finset V, Legal (graph s) s.d N ∧
      ∀ A, success (graph s) N (faults s) (core false) (core true) A := by
  let x : V := core false
  let y : V := core true
  have sz : (kept x).card = s.d := sizeCore _
  obtain ⟨i,m⟩ := card_pos.mp (show 0 < (kept x).card by omega)
  let N := fun j : V => if j = x then insert y ((kept x).erase i) else kept j
  have present : y ∉ kept x := (noKept (mem_insert_self ..) (mem_insert_self ..)).1
  refine ⟨N,?_,?_⟩
  · intro j
    by_cases k : j = x
    · subst j
      simp only [N,ite_true]
      have ⟨sub,len⟩ := legal hd x
      refine ⟨insert_subset (mem_nbr.mpr (adjacent s)) (Subset.trans (erase_subset ..) sub),?_⟩
      rw [card_insert_of_notMem (fun e => present (mem_of_mem_erase e)),card_erase_of_mem m]
      omega
    simpa [N,k] using legal hd j
  intro A
  have m1 : y ∈ N x := by simp [N]
  have g : Adj (output N A) x y := ⟨(adjacent s).1,
    mem_union_left _ (mem_biUnion.mpr ⟨x,mem_univ _,mem_image_of_mem _ m1⟩)⟩
  exact (edge _ (live _ _) (live _ _) g).trans le_self_add

end
end VFTEmulators.Bern
