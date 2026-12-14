import OnlineReachabilityPreservers.RaffleGap

/-! The loss budget pays for arbitrary erasures beyond one width
per path and for marked comparisons at inverse path-dependent rates. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Raffle
open Finset SharedBins
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn
variable {n p k M : ℕ} {I Ω T : Type*} [LinearOrder I] [Fintype I]
  {q u : I → ℕ} {c : ∀ i, Ω → Fin (q i)} {rows : I → List (Fin n)}
  {j : T → I} {x y : T → Fin n}

variable [Fintype T]

def Affordable (d : I → ℕ) (L p M : ℕ) (rows : I → List (Fin n)) (j : T → I) :=
  160*(9*p.factorial*missing d L rows + 10*∑ t, p.factorial/(d (j t)/L)) ≤
    11*p.factorial*M

theorem charge {S A Q E B : ℕ} (excess : 7*M < 15*A)
    (share : 31*A ≤ 32*(S+E)) (price : 160*(9*Q*E + 10*B) ≤ 11*Q*M) :
    4*Q*M + 10*B ≤ 9*Q*S := by
  nlinarith only [Nat.mul_le_mul_left Q excess.le,Nat.mul_le_mul_left Q share,price]

theorem bands (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) k)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : 8*p < M)
    (d : I → ℕ) (high : ∀ i, 4*M/p < d i) (small : ∀ i, (rows i).length ≤ d i)
    (mass : ∑ i, d i ≤ M) (excess : 7*M < 15*∑ i, (d i - 4*M/p))
    (ne : ∀ t, x t ≠ y t) (cheaply : Affordable d (4*M/p) p M rows j)
    (good : Near d rows j x y k) : Cascade.Result n p k M := by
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
  have comp : Compatible (strip d s rows) j x y k (residue (Q := p.factorial) pq) := by
    apply compatible
    intro i l h
    change top d s i / L ∣ top d s l / L
    rw [same d s ss pos good h]
  have under i := part d s rows i
  have legal : BridgeFree (Before (strip d s rows)) k :=
    free.split_list_vertices_any id (fun {i _ _} e => listBefore_of_sublist (ss i) (under i) e)
  have pay := charge (Q := p.factorial) (B := ∑ t, p.factorial/(d (j t)/L))
    excess (remaining d s pl pos low rows) cheaply
  have less := sum_le_sum (s := univ) fun t _ =>
    Nat.div_le_div_left (a := p.factorial) (minq (j t)) (pn (j t))
  apply clean (fun i => (under i).nodup (ss i)) legal hn hp dense long
    ((sum_le_sum fun i _ => (under i).length_le.trans (small i)).trans mass)
    (balanced pq div) ne comp room
  rw [Fintype.card_fin]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left 10 less) _).trans pay

end OnlineReachabilityPreservers.Raffle
