import SliceTokenDirectory
import GreedyShortcuts.ChainCoverFlowBuckets

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open Buckets

/-- Forget the machine pointers and retain the pure tree and its bag. -/
theorem TokenBlockAt.abstract {k base past h root : ℕ} {mem : ℕ → ℕ} {tokens : List (Fin k)}
    (hBlock : TokenBlockAt k mem base past h root tokens) :
    ∃ block : Block (Fin k) h, block.contents = (tokens : Multiset (Fin k)) := by
  induction hBlock with
  | leaf token => exact ⟨.leaf token,rfl⟩
  | join _ _ _ _ _ _ _ ih₁ ih₂ =>
    obtain ⟨left,hLeft⟩ := ih₁
    obtain ⟨right,hRight⟩ := ih₂
    exact ⟨.join left right,by simp only [Block.contents,hLeft,hRight,Multiset.coe_add]⟩

/-- The machine directory and the pure sweep use opposite slot orders.
Their token multisets agree exactly. -/
theorem TokenSlotsAt.abstract {k base past addr : ℕ} {mem : ℕ → ℕ}
    {physical : List (Option (TokenBlockRef k))} (hSlots : TokenSlotsAt mem base past addr 0 physical) :
    ∃ model : Slots (Fin k) physical.length, model.contents = tokenSlotContents physical := by
  induction physical using List.reverseRecOn with
  | nil => exact ⟨.nil,rfl⟩
  | append_singleton low high ih =>
    obtain ⟨hLow,hHigh⟩ := hSlots.split_append low [high]
    obtain ⟨old,hOld⟩ := ih hLow
    have hl : (low++[high]).length = low.length+1 := by simp
    have hHeight (o : Option (Block (Fin k) low.length)) :
        ∃ model : Slots (Fin k) (low++[high]).length, model.contents = (Slots.cons o old).contents := by
      rw [hl]
      exact ⟨.cons o old,rfl⟩
    cases high with
    | none =>
      obtain ⟨model,hModel⟩ := hHeight none
      refine ⟨model,?_⟩
      rw [hModel,tokenSlotContents_append]
      change 0+old.contents = tokenSlotContents low+0
      simp [hOld]
    | some high =>
      have hTop : TokenBlockAt k mem base past low.length high.root high.members := by
        simpa only [Nat.zero_add] using hHigh.2.1
      obtain ⟨top,hTopContents⟩ := hTop.abstract
      obtain ⟨model,hModel⟩ := hHeight (some top)
      refine ⟨model,?_⟩
      rw [hModel,tokenSlotContents_append]
      change top.contents+old.contents = tokenSlotContents low+((high.members : Multiset (Fin k))+0)
      rw [hTopContents,hOld,add_zero,add_comm]

end GreedyShortcuts.ChainCoverFlow.SparseInput
