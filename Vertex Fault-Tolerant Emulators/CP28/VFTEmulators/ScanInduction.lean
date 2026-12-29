import VFTEmulators.ScanInitial
namespace VFTEmulators.Gadget
open Finset N FilterFan
open scoped Classical ENNReal
noncomputable section
variable {m p d b : ℕ} (J : Net m) (R : Finset (Coin (N m p)))

variable (b : ℕ) (c : PathCoins (N m p) d)
def pastState (e : Sym2 (N m p)) := run J b c (front J p e)
theorem ready {e : Sym2 (N m p)} (g : e ∈ input J p) (big : 3*m+6 < b)
    (ih : (pastState J b c e).1.toFinset = prior J (picked J c) e) :
    agree (pastState J b c e).2 (H J (picked J c) e) := by
  have h := reconstruct J b c big _ _ (firstPart J e).1 (firstPart J e).2.1
  unfold pastState at ih
  rw [ih,restrictPrior J c e g] at h
  exact h
theorem transition {e : Sym2 (N m p)} (g : e ∈ input J p)
    (a : agree (pastState J b c e).2 (H J (picked J c) e)) :
    Gate J (pastState J b c e).2 e ↔ e ∈ span J (picked J c) := by
  rw [rule,and_iff_right g]
  exact exists_congr (sameTest J a e)

theorem stages (big : 3*m+6 < b) (l : List (Sym2 (N m p))) (ord : initial J l) :
    (run J b c l).1.toFinset = (span J (picked J c)) ∩ l.toFinset := by
  induction l using List.reverseRecOn with
  | nil => change (∅ : Graph _) = _;simp
  | append_singleton l e ih =>
    obtain ⟨sub,g,eq⟩ := shorten J ord
    have prev := ih sub
    have pe : (pastState J b c e).1.toFinset = prior J (picked J c) e := by
      unfold pastState;rw [← eq,prev,eq]
      ext f
      rw [mem_inter,List.mem_toFinset,earlierMem,prior_mem]
      exact ⟨fun a => ⟨a.1,a.2.2⟩,fun a => ⟨a.1,((rule J _ _).mp a.1).1,a.2⟩⟩
    have test := transition J b c g (ready J b c g big pe)
    unfold pastState at test
    rw [← eq] at test
    rw [evolve]
    split_ifs with gate
    · have yes := test.mp gate
      dsimp only
      ext f
      simp only [List.toFinset_append,prev,mem_union,mem_inter,List.mem_toFinset,List.mem_singleton]
      grind
    have no := mt test.mpr gate
    ext f
    rw [prev,List.toFinset_append]
    simp only [mem_union,mem_inter,List.mem_toFinset,List.mem_singleton]
    grind

theorem history (big : 3*m+6 < b) (e : Sym2 (N m p)) :
    (pastState J b c e).1.toFinset = prior J (picked J c) e := by
  rw [pastState,stages J b c big _ (firstPart J e)]
  ext f
  rw [mem_inter,List.mem_toFinset,earlierMem,prior_mem]
  exact ⟨fun a => ⟨a.1,a.2.2⟩,fun a => ⟨a.1,((rule J _ _).mp a.1).1,a.2⟩⟩
theorem finalSpan (big : 3*m+6 < b) :
    (run J b c (queue J p)).1.toFinset = span J (picked J c) := by
  rw [stages J b c big _ (queueInitial J)]
  exact inter_eq_left.mpr fun e g => List.mem_toFinset.mpr ((seqMem J).mpr (((rule J _ _).mp g).1))

end
end VFTEmulators.Gadget
