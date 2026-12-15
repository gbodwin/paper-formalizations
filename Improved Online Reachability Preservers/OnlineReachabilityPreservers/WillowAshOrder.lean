import OnlineReachabilityPreservers.WillowAshBins

/-! Use path positions to order the bins. Keep a cut separating scores from retained positions. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Ash
open Finset Comparison HalfCrossing Crest Willow
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {src rows : Family n p} {i : Fin p} {x y z w : Fin n}
theorem batch (path : List (Fin n)) (nd : path.Nodup)
    (pw : 0 < W) (s : Finset (Fin n)) (on : s ⊆ path.toFinset)
    (f : Fin n → ℕ) (cap : ∀ x, f x ≤ path.length/W)
    (low : ∀ x ∈ s, f x < path.idxOf x / W) :
    ∃ t ⊆ s, s.card ≤ 5*t.card ∧
    ∃ tag : Fin n → Fin (2*(path.length/W)+1),
      (∀ k, (t.filter fun x => tag x = k).card ≤ W) ∧
      (∀ x y, tag x = tag y → f x = f y) ∧
      (∀ x ∈ t, ∀ y ∈ t, path.idxOf x / W ≠ f y) ∧
      ∀ x y z, path.idxOf x < path.idxOf y → path.idxOf y < path.idxOf z →
        f x = f y → tag x = tag z → tag x = tag y := by
  let B := Fin (path.length/W+1)
  let score (x) : B := ⟨f x,Nat.lt_succ_of_le (cap x)⟩
  let pos (x) : B := ⟨path.idxOf x/W,Nat.lt_succ_of_le (Nat.div_le_div_right List.idxOf_le_length)⟩
  obtain ⟨t,part,big,cut⟩ := exists_fifth_equal_or_cut s pos score
  have sep : ∀ x ∈ t, ∀ y ∈ t, pos x ≠ score y := by
    rcases cut with eq|h
    · intro x hx
      exact ((low x (part hx)).ne' (congrArg Fin.val (eq x hx))).elim
    exact h
  let g (x : Fin n) := toLex (path.idxOf x,x)
  let order := LinearOrder.lift' g (fun x y e => congrArg (fun z => (ofLex z).2) e)
  have bins := @convex_bins (Fin n) order _ _ _ (part.trans on) _ pw
  rw [List.toFinset_card_of_nodup nd] at bins
  obtain ⟨a,size,fit,same,mid⟩ := bins score
  let tag (x) : Fin (2*(path.length/W)+1) := ⟨a x,size x⟩
  refine ⟨t,part,big,tag,?_,fun x y h => congrArg Fin.val (same _ _ (congrArg Fin.val h)),
    fun x hx y hy e => sep x hx y hy (Fin.ext e),?_⟩
  · intro k
    refine (card_le_card ?_).trans (fit k.val)
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,congrArg Fin.val (mem_filter.mp hx).2⟩
  intro x y z xy yz eq outer
  exact Fin.ext (mid x y z (Prod.Lex.le_iff.mpr (.inl xy))
    (Prod.Lex.le_iff.mpr (.inl yz)) (Fin.ext eq) (congrArg Fin.val outer))

end OnlineReachabilityPreservers.Ash
