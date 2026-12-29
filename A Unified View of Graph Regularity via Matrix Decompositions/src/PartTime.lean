import PartExtras1
namespace GraphRegularity.Gate.Trial.Partition
open Machine Addr Cost
variable {n b U κ k : ℕ} {A : MatrixQ n} {C ε : ℚ}
variable {α : Type} {o : Weak.Port α} {q : OracleQ n}
open Growth
open Handoff.Transport (buffered bufferedT fee)
abbrev charge (n b U : ℕ) := Handoff.Transport.price n (Calib.width n b) U
abbrev allowance (u n b : ℕ) := fee u n (Calib.width n b)
theorem service (u : ℕ) :
    Poly (fun p => charge p.1 p.2.1 (allowance u p.1 p.2.1)) := by
  simp only [charge,Handoff.Transport.cost]
  have t := add first (constant 1)
  have m := mul (mul first first) (add (g_Calib_width first second) (constant 1))
  exact add (add (add (Handoff.Transport.power (add m (constant 2)) u) (mul (constant 4) m))
    (mul (constant 2) (add t t))) (constant 9)
theorem polynomial (u : ℕ) :
    ∃ d : ℕ, ∀ n b U : ℕ, U ≤ allowance u n b →
      weakCost n b (charge n b U) ≤ (n+b+2)^d ∧ strongCost n b (charge n b U) ≤ (n+b+2)^d := by
  obtain ⟨d,h⟩ := add (g_Trial_Partition_weakCost first second (service u))
    (g_Trial_Partition_strongCost first second (service u))
  refine ⟨d,?_⟩
  intro n b U a
  have j : charge n b U ≤ charge n b (allowance u n b) := by
    simp only [charge,Handoff.Transport.cost]; gcongr
  have t : weakCost n b (charge n b (allowance u n b)) +
      strongCost n b (charge n b (allowance u n b)) ≤ (n+b+2)^d := h (n,b,0)
  constructor
  · refine le_trans ?_ ((Nat.le_add_right _ _).trans t)
    rw [weakFee n b (charge n b U),weakFee n b (charge n b (allowance u n b))]
    gcongr
  · refine le_trans ?_ ((Nat.le_add_left _ _).trans t)
    rw [strongFee n b (charge n b U),strongFee n b (charge n b (allowance u n b))]
    gcongr
theorem exchange (h : Weak.Interface o q (Calib.bits n b) U) :
    Weak.Interface (buffered o) q (Calib.bits n b) (charge n b U) :=
  bufferedT h
end GraphRegularity.Gate.Trial.Partition
