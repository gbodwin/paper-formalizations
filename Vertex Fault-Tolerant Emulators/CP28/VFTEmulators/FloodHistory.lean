import VFTEmulators.FloodOrder
namespace VFTEmulators.Overflow
open Finset
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 800000
open Node
variable {c : Spec}
local notation "ff" => c.f
open VFTEmulators.Gadget (Coin mix draws agree bonus legs)
variable (tape : PathCoins (Node c) c.d)
def pastState (e : Sym2 (Node c)) := run tape (front e)
theorem ready {e : Sym2 (Node c)} (big : Room c)
    (ih : (pastState tape e).1.toFinset = prior (draws rank tape) e) :
    agree (pastState tape e).2 (H (draws rank tape) e) := by
  have h := reconstruct tape big _ _ (firstPart e).1 (firstPart e).2.1
  unfold pastState at ih
  rw [ih] at h
  exact h
theorem transition {e : Sym2 (Node c)} (g : e ∈ input c)
    (a : agree (pastState tape e).2 (H (draws rank tape) e)) :
    Gate (pastState tape e).2 e ↔ e ∈ span (draws rank tape) := by
  rw [rule,and_iff_right g]
  exact exists_congr (sameTest a e)

theorem stages (big : Room c) (l : List (Sym2 (Node c))) (ord : initial l) :
    (run tape l).1.toFinset = (span (draws rank tape)) ∩ l.toFinset := by
  induction l using List.reverseRecOn with
  | nil => change (∅ : Graph _) = _;simp
  | append_singleton l e ih =>
    obtain ⟨sub,g,eq⟩ := shorten ord
    have prev := ih sub
    have pe : (pastState tape e).1.toFinset = prior (draws rank tape) e := by
      unfold pastState;rw [← eq,prev,eq]
      ext f
      rw [mem_inter,List.mem_toFinset,earlierMem,prior_mem]
      exact ⟨fun a => ⟨a.1,a.2.2⟩,fun a => ⟨a.1,((rule _ _).mp a.1).1,a.2⟩⟩
    have test := transition tape g (ready tape big pe)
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

theorem history (big : Room c) (e : Sym2 (Node c)) :
    (pastState tape e).1.toFinset = prior (draws rank tape) e := by
  rw [pastState,stages tape big _ (firstPart e)]
  ext f
  rw [mem_inter,List.mem_toFinset,earlierMem,prior_mem]
  exact ⟨fun a => ⟨a.1,a.2.2⟩,fun a => ⟨a.1,((rule _ _).mp a.1).1,a.2⟩⟩
theorem finalSpan (big : Room c) :
    (run tape (queue c)).1.toFinset = span (draws rank tape) := by
  rw [stages tape big _ (queueInitial )]
  exact inter_eq_left.mpr fun e g => List.mem_toFinset.mpr ((seqMem ).mpr (((rule _ _).mp g).1))

end
end VFTEmulators.Overflow
