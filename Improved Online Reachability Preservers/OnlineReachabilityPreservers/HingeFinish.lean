import OnlineReachabilityPreservers.HingeReserve
import OnlineReachabilityPreservers.CascadeQuota

/-! Reduce the two enlarged budgets and prune at the original averages.
With both supports enlarged by at most 63/50, four fifths suffice. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Hinge
open Finset Raffle Tangle SharedBins
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn

def Result (n p k M : ℕ) : Prop :=
  ∃ v ≤ n, ∃ t ≤ p, ∃ out : Fin t → List (Fin v),
    (∀ i, (out i).Nodup) ∧ HalfBridgeFree (Before out) k ∧
    M ≤ 300*mass out ∧ mass out ≤ M ∧ frozenListCaps n p M out

theorem reduce {n p k M : ℕ} {V I : Type*} [dec : DecidableEq V] [Fintype V]
    [Fintype I] [LinearOrder I] (out : I → List V) (simple : ∀ i, (out i).Nodup)
    (free : HalfBridgeFree (Before out) k) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ M) (long : p ≤ M)
    (vr : 50 * Fintype.card V ≤ 63*n) (pr : 50 * Fintype.card I ≤ 63*p)
    (lc : ∀ i, (out i).length ≤ 4*M/p)
    (dc : ∀ v, (occurrences (fun i => (out i).toFinset) v).card ≤ 4*M/n)
    (small : (∑ i, (out i).length) ≤ M)
    (pay : 4*M ≤ 5*(∑ i, (out i).length)) : Result n p k M := by
  let order : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  have eq : dec = order.toDecidableEq := Subsingleton.elim _ _
  rw [eq] at free dc
  exact regularization_list_frozen_after_caps_with_ratios_of_mass
    (half := true) (k := k) (retention := 300) (vNum := 50) (vDen := 63) (pNum := 50) (pDen := 63)
    out simple free hn hp dense long (by decide) (by decide) (by decide) (by decide)
    vr pr lc dc small (by omega)

variable {n p k M : ℕ} {Ω Λ : Type*} {q : Fin n → ℕ} {r : Fin p → ℕ}
  (rows : Fin p → List (Fin n))
  (Z : Fin n → Finset (Fin p)) (c : ∀ v, Ω → Fin (q v)) (f : Fin p → Ω)
  (Y : Fin p → Finset (Fin n)) (b : ∀ i, Λ → Fin (r i)) (g : Fin n → Λ)

theorem finish (ss : ∀ i, (rows i).Nodup) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ M) (long : p ≤ M) (total : mass rows = M)
    (vroom : 50*(∑ v, q v) ≤ 63*n) (proom : 50*(∑ i, r i) ≤ 63*p)
    (deg : ∀ v d, load (Z v) (c v ∘ f) d ≤ 4*M/n)
    (len : ∀ i d, load (Y i) (b i ∘ g) d ≤ 4*M/p)
    (sub : ∀ i, Y i ⊆ (trim rows Z i).toFinset)
    (paid : 4*M ≤ 5*(∑ i, (Y i).card))
    (free : HalfBridgeFree (Before (joint rows Z c f Y b g)) k) : Result n p k M := by
  let out := joint rows Z c f Y b g
  have nd i : (trim rows Z i).Nodup := List.filter_sublist.nodup (ss i)
  have simple s : (out s).Nodup :=
    (under rows Z c f Y b g s).nodup (copy_simple rows Z c f ss _)
  have eq : (∑ s, (out s).length) = ∑ i, (Y i).card := by
    simp only [out,joint,List.length_map]
    exact Raffle.count Y g nd sub b
  have upper : (∑ i, (Y i).card) ≤ M := by
    rw [← total]
    exact sum_le_sum fun i _ => (card_le_card (sub i)).trans
      ((List.toFinset_card_of_nodup (nd i)).trans_le (List.filter_sublist.length_le))
  refine reduce out simple free hn hp dense long
    ?_ ?_ ?_ (fun u => (degree rows Z c f Y b g u).trans (deg _ _)) (eq.trans_le upper) ?_
  · simpa only [Fintype.card_sigma,Fintype.card_fin] using vroom
  · simpa only [Fintype.card_lex,Fintype.card_sigma,Fintype.card_fin] using proom
  · intro s
    simp only [out,joint,List.length_map]
    exact (Raffle.lengths Y g nd sub b s).trans_le (len _ _)
  · rw [eq]
    omega

end OnlineReachabilityPreservers.Hinge
