import OnlineReachabilityPreservers.CrestRound

/-! Use one fixed grid throughout the deletion process. The coordinates
used for exclusions may change from round to round. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Crest
open Finset Comparison RowBand
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p W k h r m M : ℕ} {K : Type} [Fintype K] {src rows : Family n p}

noncomputable def peel (src : Family n p) (W k h : ℕ) (keys : ℕ → Fin m → Cell n p → K)
    (S : Finset (Cell n p)) : ℕ → Finset (Cell n p)
  | 0 => S
  | d+1 => next src W k h (keys d) (peel src W k h keys S d)

omit [Fintype K] in
theorem shrinking (src : Family n p) (W k h : ℕ) (keys : ℕ → Fin m → Cell n p → K)
    (S : Finset (Cell n p)) : Antitone (peel src W k h keys S) := by
  apply antitone_nat_of_succ_le
  intro d
  rw [peel]
  exact filter_subset _ _

def budget (r h m : ℕ) := r*(2*(4*h)^m)

theorem one_round (ss : ∀ i, (src i).Nodup) (ok : HalfBridgeFree (Before src) k)
    (lo : 6 ≤ k) (ph : 0 < h) (hp : 0 < p) (long : p ≤ M) (cap : mass src ≤ M)
    (fail : ¬ Flat n p k M (fee (budget r h m)))
    (key : Fin m → Cell n p → K) (S : Finset (Cell n p)) (sub : S ⊆ pieceIncidences src univ) :
    r*(S \ next src (M/p) k h key S).card < M := by
  by_contra! high
  obtain ⟨T,part,paid,clear⟩ := round ss ph key (M/p) k S
  rw [Fintype.card_fin] at paid
  have funds := high.trans (Nat.mul_le_mul_left _ paid)
  rw [← mul_assoc,by_fibers T] at funds
  apply fail
  refine trim ss hp long cap (fiber T) ?_ funds (split ss ok lo clear)
  intro i x hx
  exact List.mem_toFinset.mpr (mem_pieceIncidences.mp (sub (part (fiber_mem.mp hx)))).2

def Persistent (rows : Family n p) (k r h m : ℕ) : Prop :=
  let M := mass rows
  ∀ src : Family n p, (∀ i, (src i).Sublist (rows i)) →
    ∀ S ⊆ pieceIncidences src univ, ∀ (K : Type) [Fintype K],
      ∀ keys : ℕ → Fin m → Cell n p → K, ∀ d : ℕ, 0 < d →
        r*(S \ peel src (M/p) k h keys S d).card < d*M

theorem persistence (ss : ∀ i, (rows i).Nodup) (ok : HalfBridgeFree (Before rows) k)
    (lo : 6 ≤ k) (ph : 0 < h) (hp : 0 < p) (long : p ≤ mass rows)
    (fail : ¬ Flat n p k (mass rows) (fee (budget r h m))) : Persistent rows k r h m := by
  unfold Persistent
  intro M src sub S part K _ keys d pd
  let A := peel src (M/p) k h keys S
  have below (j) : A j ⊆ S := shrinking src (M/p) k h keys S (Nat.zero_le j)
  have step (j) : r*(A j \ A (j+1)).card < M :=
    one_round (fun i => (sub i).nodup (ss i))
      (localOrderAdmissible_of_sublist (half := true) ss sub ok) lo ph hp long
      (sum_le_sum fun i _ => (sub i).length_le) fail (keys j) (A j) ((below j).trans part)
  have drop (j) : r*(S \ A (j+1)).card < r*(S \ A j).card + M := by
    have inc := shrinking src (M/p) k h keys S (show j ≤ j+1 by omega)
    have sum : (S \ A (j+1)).card = (S \ A j).card + (A j \ A (j+1)).card := by
      rw [card_sdiff_of_subset (below (j+1)),card_sdiff_of_subset (below j),
        card_sdiff_of_subset (show A (j+1) ⊆ A j from inc)]
      have := card_le_card (below j)
      have := card_le_card (show A (j+1) ⊆ A j from inc)
      omega
    rw [sum,mul_add]
    exact Nat.add_lt_add_left (step j) _
  have bound (j) : r*(S \ A j).card ≤ j*M := by
    induction j with
    | zero => simp [A,peel]
    | succ j ih => rw [Nat.succ_mul]; exact (drop j).le.trans (Nat.add_le_add_right ih _)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pd.ne'
  rw [Nat.succ_mul]
  exact (drop j).trans_le (Nat.add_le_add_right (bound j) _)

end OnlineReachabilityPreservers.Crest
