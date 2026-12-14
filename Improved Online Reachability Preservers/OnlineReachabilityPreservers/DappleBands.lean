import OnlineReachabilityPreservers.DappleCensus

/-! Keep a constant fraction with bounded length whenever a two-label
forest cover has at most linear weight. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Dapple
open Finset SharedBins Raffle Tangle
local notation "Before" => SourceAudit.BeforeIn
variable {n p k M D : ℕ} {I T : Type*} [LinearOrder I] [Fintype I] [Fintype T] [NeZero D]
  {rows : I → List (Fin n)} {j l : T → I} {x : T → Fin n} {F : T → List (Step I (Fin n))}

theorem bands (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) k)
    (hp : 0 < p) (long : 8*p < M)
    (d : I → ℕ) (high : ∀ i, 4*M/p < d i) (small : ∀ i, (rows i).length ≤ d i)
    (mass : ∑ i, d i ≤ M) (excess : 3*M ≤ 5*∑ i, (d i - 4*M/p))
    (forest : ∀ t, Forest (F t)) (loss : 16 * missing d (4*M/p) rows ≤ M)
    (cheaply : 20*Tangle.cost F (fun i => d i/(4*M/p)) (seeds n p) ≤ D*seeds n p*M)
    (plan : Two rows k (Similar d) F j l x) (diff : ∀ t, j t ≠ l t) :
    RowBand.Short n p k M (3*D) (12*D) := by
  let L := 4*M/p
  have pl : 0 < L := Nat.div_pos (by omega) hp
  have pos i : 0 < d i := pl.trans (high i)
  obtain ⟨s,low⟩ := cheap d L
  let q (i) := top d s i / L
  have room : 2*(∑ i, q i) ≤ p := slots d hp long s pos mass
  have minq (i) : d i/L ≤ q i := Nat.div_le_div_right (fit d s i (pos i)).1
  have pn (i) : 0 < d i/L := Nat.div_pos (high i).le pl
  have pq (i) := (pn i).trans_le (minq i)
  have div (i) : q i ∣ p.factorial := by
    have h := single_le_sum (f := q) (fun a _ => Nat.zero_le _) (mem_univ i)
    exact Nat.dvd_factorial (pq i) (by omega)
  let _ : NeZero p.factorial := ⟨(Nat.factorial_pos p).ne'⟩
  have comp : Refines (fun i l => top d s i = top d s l) (residue (Q := p.factorial) pq) := by
    intro i l eq z w hw
    have eq' : q i = q l := congrArg (fun m => m / L) eq
    apply Fin.ext
    change z.val % q i = w.val % q i
    rw [eq']
    exact congrArg Fin.val hw
  have under i := part d s rows i
  have legal : HalfBridgeFree (Before (strip d s rows)) k := by
    intro r len br earlier
    apply free len (br.mapPaths id Function.injective_id
      (fun i _ _ h => listBefore_of_sublist (ss i) (under i) h))
    exact earlier
  have share := remaining d s pl pos low rows
  have less := cheaper pn minq (seeds n p) F
  apply thin (fun i => (under i).nodup (ss i)) legal hp long
    ((sum_le_sum fun i _ => (under i).length_le.trans (small i)).trans mass)
    (balanced pq div) forest (strip_two s ss pos plan) comp diff (by omega)
  · unfold q
    unfold L at *
    omega
  exact (Nat.mul_le_mul_left 20 less).trans cheaply

end OnlineReachabilityPreservers.Dapple
