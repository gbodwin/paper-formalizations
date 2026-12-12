import LightEFTSpanners.CorrectedRawRun
import LightEFTSpanners.CorrectedFairBudget

/-! Join the raw-input conditional run to the finite fair-word source.
Rejected tapes count as failures even when the resulting rows happen to
be good. The bit budget here is a random-input bound. It does not include
a claim about the bit cost of processing the tape. -/
namespace LightEFTSpanners.Raw
open SimpleGraph Finset LightSpanners CorrectedRuntime Fair
variable {n : ℕ}

def order (xs : List (Row n)) (solve : Solver n) := (candidates xs (seedKeys xs solve)).1

def wordWidth (n f s : ℕ) (J : Type*) [Fintype J] (d : ℕ) :=
  width n f s (cells (Fin n) J (reps n (s+1)) d)

def sourceBits (n f s : ℕ) (J : Type*) [Fintype J] (d : ℕ) :=
  cells (Fin n) J (reps n (s+1)) d * wordWidth n f s J d

def fairRun {J : Type*} [Fintype J] [DecidableEq J]
    (xs : List (Row n)) (hv : Valid xs) (solve : Solver n)
    (indices : List J) (eligible : Key n → Finset J) (host : J → Finset (Key n))
    (f h k s : ℕ) (eps : ℚ) :
    Decoder (TapeWords (Fin n) J (reps n (s+1))
      (wordWidth n f s J (order xs solve).length) (order xs solve).length) (Result n) :=
  let z := solveSeed xs solve
  let q := (restrictRows xs z.1).map Row.key
  let c := candidates xs q
  (decode J f (reps n (s+1)) (wordWidth n f s J c.1.length) c.1).map fun a =>
    let r := CorrectedExecution.edgesWork indices q.toFinset (weight xs)
      (weight_nonneg hv) (introStretch eps k) eligible host (CorrectedVoting.assignmentTape a) h c.1
    ⟨restrictRows xs r.1,z.2,c.2,r.2⟩

/-- Host enumeration with no repeats is enough for a polynomial bound
on the number of word slots and random bits. -/
def slotBound (n s m j : ℕ) := n^2 * (128*(s+1+5)*n+1) * j * m

theorem sourceBits_le {J : Type*} [Fintype J] [DecidableEq J]
    (xs : List (Row n)) (solve : Solver n) (f s : ℕ)
    (indices : List J) (hi : indices.toFinset = univ) :
    let B := slotBound n s xs.length indices.length
    sourceBits n f s J (order xs solve).length ≤ B*(B+f+n*(s+1)+1) := by
  have hk : Fintype.card (Sym2 (Fin n)) ≤ n^2 := by
    simpa only [Fintype.card_prod,Fintype.card_fin,pow_two] using
      Fintype.card_le_of_surjective Sym2.mk.uncurry (Sym2.mk_surjective (α:=Fin n))
  have hj : Fintype.card J ≤ indices.length := by
    rw [← card_univ,← hi]
    exact List.toFinset_card_le indices
  have hl : (order xs solve).length ≤ xs.length := by
    rw [order,candidates_value,List.length_map]
    exact prepare_length _ _
  have hb : cells (Fin n) J (reps n (s+1)) (order xs solve).length ≤
      slotBound n s xs.length indices.length := by
    rw [slotBound,cells,reps_eq]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ hk) hj) hl
  dsimp only [sourceBits,wordWidth]
  exact Nat.mul_le_mul hb ((width_bound _ _ _ _).trans (by omega))

attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 800000 in
/-- Joint success of the fixed fair-tape decoder and the measured output.
Both regimes satisfy 2 f + h = q + 1. No input seed, optimal preserver,
candidate order, accuracy event or sample assignment is assumed. -/
theorem fair_conditional_run (xs : List (Row n)) (hv : Valid xs) (q f h k s : ℕ)
    (eps : ℚ) (hn : 2 ≤ n) (hbudget : 2*f+h≤q+1) (hf : 2≤f) (hh : 0<h)
    (hk : 0<k) (heps : 0<eps) (solve : Solver n) (hs : oracleOK xs q solve)
    (F : Fin (q+1) → SimpleGraph (Fin n))
    (hp : CorrectedVoting.Packing (graph xs) (edgeGraph (solveSeed xs solve).1) F)
    (indices : List (ForestComponentIndex F)) (hi : indices.toFinset = univ) :
    ∃ R, IsMinimumFTPreserver (graph xs) R (realWeight xs) q ∧
    (tapeLaw (Fin n) (ForestComponentIndex F) (reps n (s+1))
      (wordWidth n f s (ForestComponentIndex F) (order xs solve).length)
      (order xs solve).length).prob (fun x =>
        let dec := fairRun xs hv solve indices (CorrectedVoting.componentEligible univ F)
          (CorrectedVoting.componentHost F) f h k s eps
        let z := dec.value x
        dec.ok x ≠ true ∨ ¬(Valid z.rows ∧ z.rows.Sublist xs ∧
          IsEFTSpanner (graph xs) (graph z.rows) (realWeight xs) (introStretch eps k:ℝ) f ∧
          competitiveLightness (graph z.rows) R (realWeight xs) ≤
            2+256*(f:ℝ)*extremalLightness n ((1+(eps:ℝ))*(2*k))/h ∧
          z.calls ≤ xs.length ∧ z.preparation ≤ 2+xs.length*(4*xs.length+10+6*xs.length) ∧
          z.loops ≤ 1+xs.length*(indices.length*(reps n (s+1)*(distanceBudget n+2)+5)+4))) ≤
      ((n:ℝ)^s)⁻¹ := by
  obtain ⟨R,hr,hprob⟩ := conditional_run xs hv q f h k (s+1) eps hbudget hf hh hk heps
    solve hs F hp indices hi
  refine ⟨R,hr,?_⟩
  have h := transfer n f s (reps n (s+1)) hn hf (order xs solve) _ hprob
  exact h

/-- Deterministic short circuit for saturated budgets, including n = 0,1.
Return the raw list unchanged, with no calls, candidates or words required. -/
theorem saturated_run (xs : List (Row n)) (hv : Valid xs) (q f : ℕ)
    (hn : n ≤ q+2) (t : ℚ) (ht : 1 ≤ t) :
    IsEFTSpanner (graph xs) (graph xs) (realWeight xs) (t:ℝ) f ∧
    ∃ R, IsMinimumFTPreserver (graph xs) R (realWeight xs) q ∧
      R = graph xs ∧ competitiveLightness (graph xs) R (realWeight xs) ≤ 1 := by
  have hc : Fintype.card (Fin n) ≤ q+2 := by simpa using hn
  obtain ⟨R,hR⟩ := exists_minimum_preserver (graph xs) (realWeight xs) q
  exact ⟨self_eftSpanner _ _ (real_nonneg hv) (by exact_mod_cast ht) f,
         R,hR,preserver_eq_at_large_budget hR.1 hc,saturated_competitive_self hR hc⟩

end LightEFTSpanners.Raw
