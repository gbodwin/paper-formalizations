import PartScore
namespace GraphRegularity.Gate.Trial.Partition.Looped
open Machine Addr Cost Handoff
variable {n k U κ : ℕ} {ε : ℚ} {g : Fin n → Fin n → Bool}
variable {V : Type} [DecidableEq V]
open Handoff.Price
def s (p : ℕ × ℕ) := p.1+p.2+2^p.2
theorem power : Poly s (fun p => time p.1 p.2) := by
  have i : Poly s (fun p => p.1) := Handoff.Price.small _ (fun _ => ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _))
  have a : Poly s (fun p => p.2) := Handoff.Price.small _ (fun _ => ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _))
  have x : Poly s (fun p => 2^p.2) := Handoff.Price.small _ (by intro p;unfold s;omega)
  have z := constant (s:=s) 1
  have r := add (add (add (mul (constant 2) i) z) z) z
  have j := add (add z (mul (add i z) r)) i
  have w := add (add (g_Trial_Handoff_Exhaust_span a x) z) (add (mul x j) z)
  have c := g_Trial_Box_join (g_Trial_Handoff_Exhaust_buildCost a x)
    (g_Trial_Box_join a (g_Trial_Box_join w i))
  exact g_Trial_Box_join c (g_Run_duration i (mul x (add i z)))
def padBound (n D d : ℕ) := (n+n+D*(n+1)+2)^d
theorem duration :
    ∃ d : ℕ, ∀ {n D : ℕ} (g : Fin n → Fin n → Bool),
      (Loops.pool (pack (graphQ g))).card ≤ D*(n+1) →
      time n (active g) ≤ padBound n D d := by
  obtain ⟨d,h⟩ := power
  refine ⟨d,?_⟩
  intro n D g lim
  have len := TableRun.padLength (Key.vs n) (List.nodup_finRange n) (Key.Finish.fullList n)
    (B:=graphQ g) (A:=pack (graphQ g)) (fun _ => rfl)
  have le := DPTime.generated_le (pack (graphQ g))
  rw [←len,candidates,Fintype.card_fin] at le
  have e := Nat.le_of_mul_le_mul_right le (Nat.succ_pos n)
  have a : active g ≤ n := by
    unfold active;exact (List.length_filter_le _ _).trans (List.length_finRange.le)
  apply le_trans (h (n,active g))
  dsimp only [s,padBound]
  exact Nat.pow_le_pow_left (by omega) _
end GraphRegularity.Gate.Trial.Partition.Looped
