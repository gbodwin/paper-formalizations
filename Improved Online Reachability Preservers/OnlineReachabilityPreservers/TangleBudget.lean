import OnlineReachabilityPreservers.TangleStrip

/-! A weighted cover theorem with the product of rates along a forest. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Tangle
open Finset SharedBins Raffle
local notation "Before" => SourceAudit.BeforeIn
variable {n p k M : ℕ} {I T : Type*} [LinearOrder I] [Fintype I] [Fintype T]
  {rows : I → List (Fin n)} {j : T → I} {x : T → Fin n} {F : T → List (Step I (Fin n))}

def seeds (n p : ℕ) := Fintype.card (Fin n → Fin p.factorial)

def Allow (d : I → ℕ) (L p M : ℕ) (rows : I → List (Fin n)) (F : T → List (Step I (Fin n))) :=
  160*(9*seeds n p*missing d L rows + 10*cost F (fun i => d i/L) (seeds n p)) ≤
    11*seeds n p*M

omit [LinearOrder I] [Fintype I] in
theorem cheaper {q r : I → ℕ} (pos : ∀ i, 0 < r i) (up : ∀ i, r i ≤ q i)
    (N : ℕ) (F : T → List (Step I (Fin n))) : cost F q N ≤ cost F r N := by
  have bound (es : List (Step I (Fin n))) : 0 < factor r es ∧ factor r es ≤ factor q es := by
    induction es with
    | nil => exact ⟨Nat.zero_lt_one,le_rfl⟩
    | cons e es ih =>
      simp only [factor,List.map_cons,List.prod_cons]
      exact ⟨Nat.mul_pos (pos _) ih.1,Nat.mul_le_mul (up _) ih.2⟩
  exact sum_le_sum fun t _ => Nat.div_le_div_left (bound (F t)).2 (bound (F t)).1

theorem bands (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) k)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : 8*p < M)
    (d : I → ℕ) (high : ∀ i, 4*M/p < d i) (small : ∀ i, (rows i).length ≤ d i)
    (mass : ∑ i, d i ≤ M) (excess : 7*M < 15*∑ i, (d i - 4*M/p))
    (forest : ∀ t, Forest (F t)) (cheaply : Allow d (4*M/p) p M rows F)
    (plan : Cover rows k (Similar d) F j x) : Cascade.Result n p k M := by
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
  have legal : BridgeFree (Before (strip d s rows)) k :=
    free.split_list_vertices_any id (fun {i _ _} e => listBefore_of_sublist (ss i) (under i) e)
  have pay := charge (Q := seeds n p) (B := cost F (fun i => d i/L) (seeds n p))
    excess (remaining d s pl pos low rows) cheaply
  have less := cheaper pn minq (seeds n p) F
  apply Tangle.clean (fun i => (under i).nodup (ss i)) legal hn hp dense long
    ((sum_le_sum fun i _ => (under i).length_le.trans (small i)).trans mass)
    (balanced pq div) forest (restrict d s ss pos plan) comp room
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left 10 less) _).trans pay

end OnlineReachabilityPreservers.Tangle
