import OnlineReachabilityPreservers.CornerComparison
import OnlineReachabilityPreservers.ProfileFailure

/-! Relate failures of half cleaning to the actual full maximum.
The comparison is required only at the current budgets. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Corner
open Finset
variable {n p k B C j t : ℕ} {rows : Family n p}

theorem clean_of_ratio (hn : 0 < n) (hp : 0 < p)
    (top : Profile.Bound true k n p (mass rows)) (full : FullMaximum n p k B)
    (bound : mass rows ≤ C*B) :
    RowBand.Clean n p k (mass rows) (C * fullFixedCutoffLoss k) := by
  obtain ⟨base,nd,free,eq⟩ := full.1
  have pos : 0 < mass base := (hn.trans_le ((le_max_left n p).trans
    (full.dense hn hp))).trans_eq eq.symm
  obtain ⟨v,hv,q,hq,out,ss,ok,lo,hi,caps⟩ :=
    regularization_list_output_average_full_fixed_cutoff base nd free pos
  refine ⟨v,hv,q,hq,out,ss,ok.halfFree,?_,hi.trans (top base nd free.halfFree),caps⟩
  rw [← eq] at bound
  rw [mul_assoc]
  exact bound.trans (Nat.mul_le_mul_left _ lo)

theorem small_full (hn : 0 < n) (hp : 0 < p)
    (top : Profile.Bound true k n p (mass rows)) (full : FullMaximum n p k B)
    (bad : ¬ RowBand.Clean n p k (mass rows) (C * fullFixedCutoffLoss k)) :
    C * B < mass rows :=
  lt_of_not_ge fun bound => bad (clean_of_ratio hn hp top full bound)

/-- This common subset of a restriction can support adaptive requests
even when every bridge must be taken inside the restriction. -/
theorem restricted (ss : ∀ i, (rows i).Nodup) (full : FullMaximum n p k B)
    {S : Finset (Point n p)} (sub : S ⊆ pieceIncidences rows univ)
    (j : ℕ) :
    ∃ part : Family n p, (∀ i, (part i).Sublist (rows i)) ∧
      pieceIncidences part univ = S ∧
      ∃ A ⊆ S, S.card ≤ A.card + j * price (j*k) * B ∧ Play part k j A ∅ ∅ := by
  let part := erasePieceIncidences rows (pieceIncidences rows univ \ S)
  have little (i) : (part i).Sublist (rows i) := erasePieceIncidences_sublist ..
  have nd (i) := (little i).nodup (ss i)
  have eq : pieceIncidences part univ = S := by
    unfold part
    rw [pieceIncidences_erase,sdiff_sdiff_right_self]
    exact inter_eq_right.mpr sub
  have proof := supply nd full j
  unfold mass at proof
  rw [← pieceIncidences_card nd univ,eq] at proof
  exact ⟨part,little,eq,proof⟩

end OnlineReachabilityPreservers.Comparison.Corner
