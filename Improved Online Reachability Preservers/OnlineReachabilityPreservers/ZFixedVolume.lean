import OnlineReachabilityPreservers.ZFixedLeg

/-! The auxiliary thinning for the counting argument occurs after
the two reserves have been fixed. It does not move the block cuts. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.FixedReturn
open Finset Detour OrderedExpansion Comparison MixedBlock
local notation "Before" => SourceAudit.BeforeIn
variable {n p W r k : ℕ} {rows kept : Family n p}
  {S U T : Fin p → Finset (Fin n)}

theorem volume (ss : ∀ i, (rows i).Nodup) (nd : ∀ i, (kept i).Nodup)
    (base : Base rows kept k) (budget : 2*r+6 ≤ k)
    (hn : 0 < n) (hp : 0 < p) (slots : Fintype.card (ListBlockIndex rows W) ≤ 3*p)
    (inside : ∀ i v, v ∈ kept i → v ∈ T i) (sub : ∀ i, T i ⊆ U i)
    (incl : ∀ i, U i ⊆ (rows i).toFinset)
    (first : Stock rows W r S U) (second : Stock rows W r U T)
    (large : 72*max n p ≤ Comparison.mass kept) :
    (Comparison.mass kept)^6 ≤ 72^6*(n^4*p^3) := by
  let A := Comparison.mass kept
  let pieces := marked rows W (fun i => (kept i).toFinset)
  have simple (j) : (pieces j).Nodup :=
    List.filter_sublist.nodup (List.filter_sublist.nodup (ss j.fst))
  have total : (∑ j, (pieces j).length) = A := by
    change (∑ j : Σ i : Fin p, Fin (blockCount (rows i).toFinset W),
      (pieces j).length) = _
    rw [Fintype.sum_sigma]
    exact sum_congr rfl fun i _ => (MixedBlock.mass _ (ss i) _ (fun v m =>
      incl i (sub i (inside i v (List.mem_toFinset.mp m)))) W).trans (List.toFinset_card_of_nodup (nd i))
  have dis {i j : ListBlockIndex rows W} {x} (eq : i.fst = j.fst)
      (left : x ∈ pieces i) (right : x ∈ pieces j) : i = j := by
    by_contra ne
    exact splitListPaths_disjoint ne eq (List.mem_of_mem_filter left) (List.mem_of_mem_filter right)
  have good {j x y} (step : Before pieces j x y) :
      Leg rows (fun i => (U i).toList) kept r j.fst x y := by
    have original := (splitListPaths_disjointContiguousPieces rows W).project ss
      (listBefore_of_sublist (paths := splitListPaths rows W) (cut := pieces)
        (List.filter_sublist.nodup (ss j.fst)) List.filter_sublist step)
    obtain ⟨_,lx,xm⟩ := mem_marked.mp step.1
    obtain ⟨_,ly,ym⟩ := mem_marked.mp step.2.1
    exact leg base inside sub first second
      (reflect base original (List.mem_toFinset.mp xm) (List.mem_toFinset.mp ym)) (lx.trans ly.symm)
  apply Cascade.size hn hp large
  let D := A/(12*n)
  let L := A/(36*p)
  have big : 3*(Fintype.card (ListBlockIndex rows W)*L+n*D) < ∑ j, (pieces j).length := by
    have d : 12*n*D ≤ A := Nat.mul_div_le ..
    have l : 36*p*L ≤ A := Nat.mul_div_le ..
    have b := Nat.mul_le_mul_right L slots
    rw [mul_assoc] at d l b
    rw [total]
    change 72*max n p ≤ A at large
    omega
  obtain ⟨_,_,seed⟩ := OrderedExpansion.root pieces simple Sigma.fst (block_parent_mono _ _)
    (fun {_ _ _} => dis) _ (fun {_ _ _} => good) big
  exact OrderedExpansion.tree base budget seed

end OnlineReachabilityPreservers.FixedReturn
