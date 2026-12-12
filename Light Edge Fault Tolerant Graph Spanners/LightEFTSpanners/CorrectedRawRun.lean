import LightEFTSpanners.CorrectedRawSeed
import LightEFTSpanners.CorrectedOrderedProbability
import LightEFTSpanners.CorrectedRuntimeIntroGuarantees

/-! Conditional composition with the actual, tail-first voting loop.
The caller still implements the LP solver, computes component hosts and
supplies independent batches. Only the named metrics are charged. -/
namespace LightEFTSpanners.Raw
open SimpleGraph Finset LightSpanners CorrectedRuntime
variable {n : ℕ}

structure Result (n : ℕ) where
  rows : List (Row n)
  calls : ℕ
  preparation : ℕ
  loops : ℕ

def run {J : Type*} [DecidableEq J] (xs : List (Row n)) (hv : Valid xs)
    (solve : Solver n) (indices : List J) (eligible : Key n → Finset J)
    (host : J → Finset (Key n)) (t : ℚ) (h : ℕ) (tape : CorrectedVoting.Tape (Fin n) J) :
    Result n :=
  let z := solveSeed xs solve
  let q := (restrictRows xs z.1).map Row.key
  let c := candidates xs q
  let r := CorrectedExecution.edgesWork indices q.toFinset (weight xs)
    (weight_nonneg hv) t eligible host tape h c.1
  ⟨restrictRows xs r.1,z.2,c.2,r.2⟩

theorem restrict_graph {xs : List (Row n)} (hv : Valid xs) {E : Finset (Key n)}
    (hl : edgeGraph E ≤ graph xs) : graph (restrictRows xs E) = edgeGraph E := by
  apply SimpleGraph.edgeSet_injective
  ext e
  rw [graph_mem (restrict_valid hv E)]
  constructor
  · intro h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    have hh := List.mem_filter.mp hr
    have hn := (graph xs).not_isDiag_of_mem_edgeSet
      ((graph_mem hv r.key).mpr (List.mem_map_of_mem hh.1))
    exact (mem_edgeGraph _ _).mpr ⟨of_decide_eq_true hh.2,hn⟩
  · intro h
    have he := (mem_edgeGraph E e).mp h
    have hem := (graph_mem hv e).mp (edgeSet_mono hl h)
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hem
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hr,decide_eq_true he.1⟩)

attribute [local instance] Classical.propDecidable

def reps (n s : ℕ) := CorrectedVoting.polynomialRepetitions (Fintype.card (Fin n)) s

@[simp] theorem reps_eq (n s : ℕ) : reps n s = 128*(s+5)*n+1 := by
  simp [reps,CorrectedVoting.polynomialRepetitions]

theorem conditional_run (xs : List (Row n)) (hv : Valid xs) (q f h k s : ℕ)
    (eps : ℚ) (hbudget : 2*f+h≤q+1) (hf : 2≤f) (hh : 0<h) (hk : 0<k) (heps : 0<eps)
    (solve : Solver n) (hs : oracleOK xs q solve)
    (F : Fin (q+1) → SimpleGraph (Fin n))
    (hp : CorrectedVoting.Packing (graph xs) (edgeGraph (solveSeed xs solve).1) F)
    (indices : List (ForestComponentIndex F)) (hi : indices.toFinset = univ) :
    ∃ R, IsMinimumFTPreserver (graph xs) R (realWeight xs) q ∧
    (CorrectedVoting.executionLaw (V:=Fin n) (J:=ForestComponentIndex F) f hf
      (reps n s) (candidates xs (seedKeys xs solve)).1).prob (fun a =>
        let z := run xs hv solve indices (CorrectedVoting.componentEligible univ F)
          (CorrectedVoting.componentHost F) (introStretch eps k) h (CorrectedVoting.assignmentTape a)
        ¬(Valid z.rows ∧ z.rows.Sublist xs ∧
          IsEFTSpanner (graph xs) (graph z.rows) (realWeight xs) (introStretch eps k:ℝ) f ∧
          competitiveLightness (graph z.rows) R (realWeight xs) ≤
            2+256*(f:ℝ)*extremalLightness n ((1+(eps:ℝ))*(2*k))/h ∧
          z.calls ≤ xs.length ∧ z.preparation ≤ 2+xs.length*(4*xs.length+10+6*xs.length) ∧
          z.loops ≤ 1+xs.length*(indices.length*(reps n s*(distanceBudget n+2)+5)+4))) ≤
      ((n:ℝ)^s)⁻¹ := by
  unfold reps
  let Q := edgeGraph (solveSeed xs solve).1
  obtain ⟨R,hr⟩ := exists_minimum_preserver (graph xs) (realWeight xs) q
  obtain ⟨hrep,hq,hcalls,happrox,hl⟩ := raw_seed_spec hv hs
  refine ⟨R,hr,?_⟩
  have hm := ordered_measured (graph xs) Q R (weight xs) q f h k s (introEpsilon eps k)
    hq (happrox R hr.1) hbudget hf hh hk (introEpsilon_pos heps hk)
    (weight_nonneg hv) (positive hv) hl hp indices hi
  rw [paperStretch_introEpsilon eps hk] at hm
  have hkeys : (seedKeys xs solve).toFinset = Q.edgeFinset := by
    ext e
    rw [List.mem_toFinset,mem_edgeFinset]
    exact hrep e
  have hlen : (seedKeys xs solve).length ≤ xs.length := by
    rw [seedKeys,List.length_map]
    exact List.length_filter_le _ _
  have hc := candidates_work xs (seedKeys xs solve)
  have hlc : (candidates xs (seedKeys xs solve)).1.length ≤ xs.length := by
    rw [candidates_value,List.length_map]
    exact prepare_length _ _
  apply (FiniteProbability.Law.prob_mono _ ?_).trans hm
  intro a bad z good
  dsimp only [z] at good
  apply bad
  obtain ⟨hsp,hlight,hcost⟩ := good
  rw [introStretch_threshold] at hlight
  simp only [run,← show seedKeys xs solve =
    (restrictRows xs (solveSeed xs solve).1).map Row.key from rfl,hkeys]
  rw [restrict_graph hv hsp.1]
  refine ⟨restrict_valid hv _,List.filter_sublist,hsp,hlight,hcalls,hc.trans ?_,hcost.trans ?_⟩
  · exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hlc) _

end LightEFTSpanners.Raw
