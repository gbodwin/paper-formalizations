import Spanning.Simulation

/-! A quantitative result for both query interfaces, with separate budgets
for requested samples and for updates. The ideal sampler is explicit in
the statement. -/
namespace Spanning.Sampling.Machine
open Finset State
variable {n : ℕ}
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]

def drawsBound (n L R j : ℕ) := (2*L+1)*n*(3*R*j)

def changesBound (n L : ℕ) := 2*n + (L*(6*n) + 4*n + (n+L)*(height n+1))

def goodOutput (I : Input n) (ε : K) (D U : ℕ) (x : Outcome n) :=
  x.draws ≤ D ∧ x.updates ≤ U ∧
    ∃ H, Spans I.graph H ∧ (H.card : K) ≤ (1+ε)*n ∧
      (∀ v w, ((x.code.ordinary I v w).1 = true ↔ key v w ∈ H) ∧
        (x.code.ordinary I v w).2 = height n+4) ∧
      (∀ v w, key v w ∈ I.graph →
        ((x.code.promised v w).1 = true ↔ key v w ∈ H) ∧
        (x.code.promised v w).2 = height n+3)

omit [FloorSemiring K] [IsStrictOrderedRing K] in
theorem output_ok {I : Input n} {ε : K} {z : RunState (Vertex n)} {x : Outcome n}
    {D U : ℕ} (r : Simulates I D U z x) (ok : correct I ε z) :
    goodOutput I ε D U x := by
  refine ⟨r.draws,r.updates,output I.graph z.cur,ok.1,ok.2.1,r.oracle.full I,?_⟩
  intro v w edge
  obtain ⟨eq,cost⟩ := r.oracle.answer v w
  exact ⟨by rw [eq]; exact strong_spec z.cur I _ _ edge,cost⟩

open Classical in
theorem uniform_machine (I : Input n) (o : Order n) (hn : 2 ≤ n)
    {ε : K} (ep : 0 < ε) (es : ε < 1) :
    let L := Nat.clog 2 n
    let R := factor ε L
    let j := L*99
    let D := drawsBound n L R j
    let U := changesBound n L
    Dice.prob (fun x => ¬goodOutput I ε D U x)
      (execute I o L R j (n+L) initial (init I o) 0 (2*n)) * ((n^97 : ℕ) : ℚ) ≤ 1 := by
  intro L R j D U
  have card : Fintype.card (Vertex n) = n := Fintype.card_fin _
  have short : 2^(L-1) ≤ Fintype.card (Vertex n) := by
    rw [card]
    exact (Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hn).le
  apply le_trans _ (ideal_decoder I hn ep es)
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply simulate (D := D) (U := U) o (initial_ok I o) short
  · rw [Nat.zero_add]
    unfold D drawsBound
    apply Nat.mul_le_mul_right
    simp only [credits,initial,Nat.sub_zero,card]
    have h : ((start (V := Vertex n)).low 0).card ≤ n := by
      simpa [Vertex] using card_le_univ ((start (V := Vertex n)).low 0)
    exact (Nat.add_le_add_left h _).trans (le_of_eq (by ring))
  · have h : (vertices (start (V := Vertex n)) 0).card ≤ n := by
      simpa [Vertex] using card_le_univ (vertices (start (V := Vertex n)) 0)
    simp only [U,changesBound,potential,initial,Nat.sub_zero]
    omega
  · intro z x r fail ok
    exact fail (output_ok r ok)

end Spanning.Sampling.Machine
