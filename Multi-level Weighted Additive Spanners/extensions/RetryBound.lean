import FirstSet
namespace MLWAS.FirstSet
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {G : Graph V} {T : ℕ → Finset V}
  {S : Finset V} {w : Repair.Weights V} {g t : ℕ}

abbrev Draw (G : Graph V) (w : Repair.Weights V) (g : ℕ) :=
  Fin (Repair.reps G (Repair.root V).B (4*g)) → Fin (Repair.mass G w)

def rejected (G : Graph V) (S : Finset V) (w : Repair.Weights V) (g : ℕ) :=
  univ.filter fun u : Draw G w g =>
    Repair.Retry G S (Repair.root V) w g (Repair.imageOf (Repair.pick G w) u)

def risk (G : Graph V) (S : Finset V) (w : Repair.Weights V) (g : ℕ) : ℝ :=
  ((rejected G S w g).card:ℝ) / Fintype.card (Draw G w g)

theorem state_risk (m : 0 < G.E.card)
    (tr : Repair.Trace G S (Repair.root V) g t w) :
    0 ≤ risk G S w g ∧ risk G S w g ≤ (1:ℝ)/2 := by
  have hm := Repair.update_mass (Repair.updates_of_trace tr) m
  have n : 0 < Fintype.card (Draw G w g) := by
    simp only [Draw,Fintype.card_fun,Fintype.card_fin]
    positivity
  have b : (rejected G S w g).card*2 ≤ Fintype.card (Draw G w g) := by
    simp only [Draw,Fintype.card_fun,Fintype.card_fin]
    exact Repair.retry_count hm (Repair.root V) S g
  unfold risk
  refine ⟨by positivity, (div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 2)).mpr ?_⟩
  rw [one_mul]
  exact_mod_cast b

/-- Number of uniform sequences of j successive retry outcomes, relative to
    all sequences of j fresh independent vectors at a fixed state. -/
theorem tail_count (m : 0 < G.E.card)
    (tr : Repair.Trace G S (Repair.root V) g t w) (j : ℕ) :
    (Fintype.card (Fin j → ↥(rejected G S w g)):ℝ) /
      Fintype.card (Fin j → Draw G w g) ≤ ((1:ℝ)/2)^j := by
  have a := pow_le_pow_left₀ (state_risk m tr).1 (state_risk m tr).2 j
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Nat.cast_pow]
  simpa only [risk,div_pow,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] using a

/-- Tail-sum formula for a geometric waiting time including the successful draw. -/
theorem expected_at_state (m : 0 < G.E.card)
    (tr : Repair.Trace G S (Repair.root V) g t w) :
    ∃ E : ℝ, HasSum (fun j : ℕ => risk G S w g ^ j) E ∧ E ≤ 2 := by
  obtain ⟨a,b⟩ := state_risk m tr
  have r : risk G S w g < 1 := by linarith
  refine ⟨_,hasSum_geometric_of_lt_one a r,?_⟩
  rw [← one_div]
  exact (div_le_iff₀ (by linarith : 0 < 1 - risk G S w g)).mpr (by linarith)

def slots (G : Graph V) := ∑ j ∈ range G.E.card, Repair.cap G (j+1)

omit [Fintype V] in
theorem slot_bound (G : Graph V) :
    slots G ≤ G.E.card * (2*(Repair.bits G.E.card*G.E.card+1)) := by
  unfold slots
  apply le_trans (sum_le_card_nsmul _ _ (Repair.cap G G.E.card) ?_)
  · simp [Repair.cap]
  intro j h
  have a : j+1 ≤ G.E.card := mem_range.mp h
  unfold Repair.cap
  gcongr
end
end MLWAS.FirstSet
