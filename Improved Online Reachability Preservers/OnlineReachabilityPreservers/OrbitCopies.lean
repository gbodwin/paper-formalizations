import OnlineReachabilityPreservers.OrbitBudget

/-! Keep the two reference masses separate when forming simultaneous copies. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Orbit
open Finset Raffle Tangle SharedBins Hinge
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn
variable {n p k M U : ℕ} {Ω Λ : Type*} {q : Fin n → ℕ} {r : Fin p → ℕ}
  (rows : Fin p → List (Fin n))
  (Z : Fin n → Finset (Fin p)) (c : ∀ v, Ω → Fin (q v)) (f : Fin p → Ω)
  (Y : Fin p → Finset (Fin n)) (b : ∀ i, Λ → Fin (r i)) (g : Fin n → Λ)

theorem finish (ss : ∀ i, (rows i).Nodup) (hn : 0 < n) (hp : 0 < p)
    (total : mass rows = U)
    (vroom : 50*(∑ v, q v) ≤ 63*n) (proom : 50*(∑ i, r i) ≤ 63*p)
    (deg : ∀ v d, load (Z v) (c v ∘ f) d ≤ 4*M/n)
    (len : ∀ i d, load (Y i) (b i ∘ g) d ≤ 4*M/p)
    (sub : ∀ i, Y i ⊆ (trim rows Z i).toFinset)
    (paid : 4*U ≤ 5*(∑ i, (Y i).card))
    (free : HalfBridgeFree (Before (joint rows Z c f Y b g)) k) : Small n p k M U := by
  let out := joint rows Z c f Y b g
  have nd i : (trim rows Z i).Nodup := List.filter_sublist.nodup (ss i)
  have simple s : (out s).Nodup :=
    (under rows Z c f Y b g s).nodup (copy_simple rows Z c f ss _)
  have eq : (∑ s, (out s).length) = ∑ i, (Y i).card := by
    simp only [out,joint,List.length_map]
    exact Raffle.count Y g nd sub b
  have upper : (∑ i, (Y i).card) ≤ U := by
    rw [← total]
    exact sum_le_sum fun i _ => (card_le_card (sub i)).trans
      ((List.toFinset_card_of_nodup (nd i)).trans_le (List.filter_sublist.length_le))
  let V := Σ v, Fin (q v)
  let order : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  have same : (inferInstanceAs (DecidableEq (Σ v, Fin (q v)))) = order.toDecidableEq :=
    Subsingleton.elim _ _
  have hdeg (u) := (degree rows Z c f Y b g u).trans (deg _ _)
  rw [same] at free hdeg
  refine rectangle out simple free hn hp
    ?_ ?_ ?_ hdeg (eq.trans_le upper) ?_
  · simpa only [Fintype.card_sigma,Fintype.card_fin] using vroom
  · simpa only [Fintype.card_lex,Fintype.card_sigma,Fintype.card_fin] using proom
  · intro s
    simp only [out,joint,List.length_map]
    exact (Raffle.lengths Y g nd sub b s).trans_le (len _ _)
  · rw [eq]
    omega

end OnlineReachabilityPreservers.Orbit
