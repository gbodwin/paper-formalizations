import MLWAS.ProbeRate
namespace MLWAS.Continuous.Probe
open Finset
noncomputable section
open scoped Classical
open Pack
open Repair (hubBits)
variable {V : Type} [Fintype V] {G : Continuous.Graph V} {K H F : Edges V}
  {x y z : V} {e : Sym2 V} {d i : ℝ} {S : Finset V} {D : Trip G} {T : Finset (Trip G)}
  {q : ℕ}
variable {p : Move V} {J : Groups V}

variable {U : ℕ → Finset V} {R : ℕ → Edges V} {L : ℕ}

def defect (G : Graph V) (S : Finset V) (K : Edges V) :=
  (K.card - (forced G S).card)*S.card

def multiplier (G : Graph V) (A : ℝ) :=
  2 + (2*(Pack.factor G:ℝ) + overhead G)*A

def criterion (G : Graph V) (S : Finset V) (K : Edges V) (s : ℕ) (A : ℝ) :=
  (active G S).card*(s:ℝ) ≤ (A*K.card)^2 ∨
    (defect G S K:ℝ)*Real.sqrt s ≤ A*Fintype.card V*K.card ∨ Spans G (forced G S) (2*G.W) S

theorem single (ok : Spans G K (2*G.W) S) (B : Finset V) {A : ℝ} (pos : 0 ≤ A)
    (c : criterion G S K B.card A) :
    ((solveAt G S (width V)).card:ℝ)*Real.sqrt B.card ≤
      multiplier G A*Fintype.card V*K.card := by
  unfold multiplier
  rcases c with c|c|c
  · have z : Real.sqrt (active G S).card * Real.sqrt B.card ≤ A*K.card := by
      rw [← Real.sqrt_mul (by positivity),Real.sqrt_le_iff]
      exact ⟨by positivity,c⟩
    apply (mul_le_mul_of_nonneg_right (solve_spec G S (width_pos V)).2.1 (Real.sqrt_nonneg _)).trans
    rw [mul_assoc]
    apply (mul_le_mul_of_nonneg_left z (by positivity : (0:ℝ) ≤
      2*Pack.factor G*Fintype.card V)).trans
    have u : (0:ℝ) ≤ (2+(overhead G:ℝ)*A)*Fintype.card V*K.card := by positivity
    linarith only [u]
  · have h : (solveAt G S (width V)).card ≤ width V*K.card + overhead G*defect G S K :=
      residual_size ok (width_pos V)
    apply (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr h) (Real.sqrt_nonneg _)).trans
    push_cast
    have z := mul_le_mul_of_nonneg_right (tune B) (Nat.cast_nonneg (α:=ℝ) K.card)
    have u : (0:ℝ) ≤ 2*(Pack.factor G:ℝ)*A*Fintype.card V*K.card := by positivity
    linarith only [z,u,mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α:=ℝ) (overhead G))]

  · rw [(forced_exact c _).1]
    have l := mul_le_mul (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (required ok)))
      (tune B) (by positivity) (by positivity)
    have a : Real.sqrt B.card ≤ (width V:ℝ)*Real.sqrt B.card :=
      le_mul_of_one_le_left (Real.sqrt_nonneg _) (by exact_mod_cast width_pos V)
    have u : (0:ℝ) ≤ (2*(Pack.factor G:ℝ)+overhead G)*A*Fintype.card V*K.card := by positivity
    linarith only [u, (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) (forced G S).card)).trans l]

theorem mixed (nested : Antitone U) (ok : Feasible (network G U nested) L R)
    {A : ℝ} (pos : 0 ≤ A) (c : ∀ i < L, criterion G (U i) (R i) (U 0).card A) :
    (cost L (output G U L):ℝ)*Real.sqrt (U 0).card ≤
      4*multiplier G A*Fintype.card V*cost L R := by
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (prefix_cost ..))
    (Real.sqrt_nonneg _)).trans
  unfold cost
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum,Nat.cast_sum,mul_assoc, sum_mul,
    mul_assoc (4:ℝ) (multiplier G A),mul_assoc (4:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [mul_sum]
  apply sum_le_sum
  intro i h
  exact single (ok.1 i (mem_range.mp h)) (U 0) pos (c i (mem_range.mp h))

theorem rigid (nested : Antitone U) (ok : Feasible (network G U nested) L R)
    (active0 : (U 0).card ≤ (active G (U 0)).card)
    (upper : ∀ i < L, 0 < i → Spans G (forced G (U i)) (2*G.W) (U i)) :
    (cost L (output G U L):ℝ)*Real.sqrt (U 0).card ≤
      4*multiplier G 2*Fintype.card V*cost L R := by
  apply mixed nested ok (by norm_num)
  intro i hi
  have g : Spans G (R i) (2*G.W) (U i) := ok.1 i hi
  by_cases z : i = 0
  · subst i
    have v := active_lower g
    left
    rw [sq]
    exact_mod_cast Nat.mul_le_mul v (active0.trans v)
  exact Or.inr (Or.inr (upper i hi (Nat.pos_of_ne_zero z)))

end
end MLWAS.Continuous.Probe

