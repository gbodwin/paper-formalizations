import OnlineReachabilityPreservers.OrderedTree
import OnlineReachabilityPreservers.CascadeVolume
import OnlineReachabilityPreservers.RowBandRange

/-! The positions admitting short returns across a block boundary
are few unless a full lattice already realizes comparable mass. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.OrderedExpansion
open Finset Detour
local notation "Before" => SourceAudit.BeforeIn
variable {n p h k W : ℕ} {rows mid kept : Fin p → List (Fin n)}
  {i j a b c d : Fin p} {x y z t u v : Fin n}
open HalfCrossing

theorem volume (ss : ∀ i, (rows i).Nodup)
    (sm : ∀ i, (mid i).Sublist (rows i)) (sk : ∀ i, (kept i).Sublist (mid i))
    (first : Reserve rows mid h) (second : Reserve mid kept h)
    (base : Base rows kept k) (budget : 2*h+6 ≤ k)
    (hn : 0 < n) (hp : 0 < p)
    (slots : Fintype.card (ListBlockIndex kept W) ≤ 3*p)
    (T : Fin p → Finset (Fin n)) (incl : ∀ i, T i ⊆ (kept i).toFinset)
    (returns : ∀ i x, x ∈ T i → Cross kept W i x h) :
    let A := ∑ i, (T i).card
    72*max n p ≤ A → A^6 ≤ 72^6*(n^4*p^3) := by
  intro A large
  let pieces := marked kept W T
  have simple (i) := ((sk i).trans (sm i)).nodup (ss i)
  have nd (j) : (pieces j).Nodup :=
    List.filter_sublist.nodup (List.filter_sublist.nodup (simple j.fst))
  have total : (∑ j, (pieces j).length) = A := by
    change (∑ j : Σ i : Fin p, Fin (blockCount (kept i).toFinset W),
      (pieces j).length) = _
    rw [Fintype.sum_sigma]
    exact sum_congr rfl fun i _ => MixedBlock.mass _ (simple i) _ (incl i) W
  have dis {i j : ListBlockIndex kept W} {x} (eq : i.fst = j.fst)
      (left : x ∈ pieces i) (right : x ∈ pieces j) : i = j := by
    by_contra ne
    exact splitListPaths_disjoint ne eq (List.mem_of_mem_filter left) (List.mem_of_mem_filter right)
  have good {j x y} (step : Before pieces j x y) : Leg rows mid kept h j.fst x y := by
    have original := (splitListPaths_disjointContiguousPieces kept W).project simple
      (listBefore_of_sublist (paths := splitListPaths kept W) (cut := pieces)
        (List.filter_sublist.nodup (simple j.fst)) List.filter_sublist step)
    exact legs ss sm sk first second original
      ((mem_marked.mp step.1).2.1.trans (mem_marked.mp step.2.1).2.1.symm)
      (returns _ _ (mem_marked.mp step.2.1).2.2)
  apply Cascade.size hn hp large
  let D := A/(12*n)
  let L := A/(36*p)
  have big : 3*(Fintype.card (ListBlockIndex kept W)*L+n*D) < ∑ j, (pieces j).length := by
    have d : 12*n*D ≤ A := Nat.mul_div_le ..
    have l : 36*p*L ≤ A := Nat.mul_div_le ..
    have b := Nat.mul_le_mul_right L slots
    rw [mul_assoc] at d l
    rw [mul_assoc] at b
    omega
  obtain ⟨_,_,seed⟩ := root pieces nd Sigma.fst (block_parent_mono _ _)
    (fun {_ _ _} => dis) _ (fun {_ _ _} => good) big
  exact tree base budget seed

end OnlineReachabilityPreservers.OrderedExpansion
