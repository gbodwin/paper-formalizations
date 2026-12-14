import OnlineReachabilityPreservers.DapplePieces

/-! Linear total weight is enough for output-average cleaning. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Dapple
open Finset Raffle Tangle
local notation "Before" => SourceAudit.BeforeIn
variable {n p k M D : ℕ} {I Ω T : Type*} [LinearOrder I] [Fintype I]
  {q u : I → ℕ} {c : ∀ i, Ω → Fin (q i)} {rows : I → List (Fin n)}
  {j l : T → I} {x : T → Fin n} {F : T → List (Step I (Fin n))} {R : I → I → Prop}

variable [Fintype T] [Fintype Ω] [Nonempty Ω] [NeZero D]

theorem thin (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) k)
    (hp : 0 < p) (long : 8*p < M)
    (upper : (∑ i, (rows i).length) ≤ M) (ok : Balanced c u)
    (forest : ∀ t, Forest (F t)) (plan : Two rows k R F j l x) (okR : Refines R c)
    (diff : ∀ t, j t ≠ l t) (room : (∑ i, q i) ≤ p)
    (large : M ≤ 2 * capacity rows q (4*M/p))
    (afford : 20*Tangle.cost F q (Fintype.card (Fin n → Ω)) ≤ D*Fintype.card (Fin n → Ω)*M) :
    RowBand.Short n p k M (3*D) (12*D) := by
  let L := 4*M/p
  let N := Fintype.card (Fin n → Ω)
  let w (t) := N / factor q (F t)
  let v (i) := min (q i*L) (rows i).length
  obtain ⟨g,b,price⟩ := pick j l w (D := D) (N := N) v diff large afford
  have sub' := sub g b rows
  have legal : HalfBridgeFree (Before (keep rows g b)) k := by
    intro r len br earlier
    apply free len (br.mapPaths id Function.injective_id
      (fun i _ _ h => listBefore_of_sublist (ss i) (sub' i) h))
    exact earlier
  apply pack (fun i => (sub' i).nodup (ss i)) legal hp long
    ((sum_le_sum fun i _ => (sub' i).length_le).trans upper)
    ok (fun t : cells j l g b => forest t.val) (Dapple.restrict g b ss plan) okR room
  have gain_eq : gain v g b = capacity (keep rows g b) q L := by
    apply sum_congr rfl
    intro i _
    by_cases h : g i = b <;> simp [v,keep,h]
  rw [gain_eq,← (cells j l g b).sum_coe_sort w] at price
  exact price

end OnlineReachabilityPreservers.Dapple
