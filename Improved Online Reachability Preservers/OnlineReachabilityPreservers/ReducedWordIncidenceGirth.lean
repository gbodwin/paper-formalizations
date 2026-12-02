import OnlineReachabilityPreservers.FiniteReducedWordPermutations
import OnlineReachabilityPreservers.IncidenceGirthCleaning

/-! Incidence supports of arbitrary finite size with no short cycles. -/

namespace OnlineReachabilityPreservers

open SimpleGraph

/-- The finite group on which the involutions act by left multiplication. -/
abbrev ReducedWordGroup (size limit : ℕ) := Equiv.Perm (ReducedWordBall size limit)

/-- The support at a group element consists of its images under the generators. -/
def reducedWordSupport {size limit : ℕ} (g : ReducedWordGroup size limit) :
    List (ReducedWordGroup size limit) :=
  List.ofFn fun i : Fin size => reducedWordPermutation i * g

/-- When the word ball contains singletons, each generator gives a distinct support vertex. -/
def reducedWordSupportEmbedding {size limit : ℕ} (positive : 0 < limit)
    (g : ReducedWordGroup size limit) : Fin size ↪ ReducedWordGroup size limit where
  toFun i := reducedWordPermutation i * g
  inj' _ _ same := reducedWordPermutation_injective positive (mul_right_cancel same)

theorem reducedWordSupportEmbedding_mem {size limit : ℕ} (positive : 0 < limit)
    (g : ReducedWordGroup size limit) (i : Fin size) :
    reducedWordSupportEmbedding positive g i ∈ reducedWordSupport g :=
  List.mem_ofFn.mpr ⟨i, rfl⟩

private abbrev IncidenceVertex (size limit : ℕ) :=
  ReducedWordGroup size limit ⊕ ReducedWordGroup size limit

private abbrev incidence {size limit : ℕ} : SimpleGraph (IncidenceVertex size limit) :=
  pathIncidenceGraph reducedWordSupport

private def based {size limit : ℕ} : IncidenceVertex size limit → ReducedWordGroup size limit :=
  Sum.elim id id

private theorem incidence_has_color {size limit : ℕ} {a b : IncidenceVertex size limit}
    (step : (incidence (size := size) (limit := limit)).Adj a b) :
    ∃ i : Fin size, based a = reducedWordPermutation i * based b := by
  cases a with
  | inl g =>
    cases b with
    | inl _ => exact step.elim
    | inr k =>
      obtain ⟨i, image⟩ := List.mem_ofFn.mp step
      refine ⟨i, ?_⟩
      change g = reducedWordPermutation i * k
      rw [← image, ← mul_assoc, reducedWordPermutation_square, one_mul]
  | inr k =>
    cases b with
    | inl g =>
      obtain ⟨i, image⟩ := List.mem_ofFn.mp step
      exact ⟨i, image.symm⟩
    | inr _ => exact step.elim

private noncomputable def incidenceColor {size limit : ℕ} {a b : IncidenceVertex size limit}
    (step : incidence.Adj a b) : Fin size :=
  Classical.choose (incidence_has_color step)

private theorem incidenceColor_effect {size limit : ℕ} {a b : IncidenceVertex size limit}
    (step : incidence.Adj a b) : based a = reducedWordPermutation (incidenceColor step) * based b :=
  Classical.choose_spec (incidence_has_color step)

private theorem incidence_backtrack {size limit : ℕ} {a b c : IncidenceVertex size limit}
    (first : incidence.Adj a b) (second : incidence.Adj b c)
    (same : incidenceColor first = incidenceColor second) : a = c := by
  have values : based a = based c := by
    calc
      based a = reducedWordPermutation (incidenceColor first) * based b := incidenceColor_effect first
      _ = (reducedWordPermutation (incidenceColor second) *
          reducedWordPermutation (incidenceColor second)) * based c := by
        rw [same, mul_assoc, ← incidenceColor_effect second]
      _ = based c := by rw [reducedWordPermutation_square, one_mul]
  cases a <;> cases b <;> cases c <;>
    first | exact first.elim | exact second.elim | exact congrArg _ values

private noncomputable def incidenceWalkColors {size limit : ℕ} {a b : IncidenceVertex size limit} :
    incidence.Walk a b → List (Fin size)
  | .nil => []
  | .cons first rest => incidenceColor first :: incidenceWalkColors rest

private theorem incidenceWalkColors_length {size limit : ℕ} {a b : IncidenceVertex size limit}
    (w : incidence.Walk a b) : (incidenceWalkColors w).length = w.length := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp only [incidenceWalkColors, List.length_cons, Walk.length_cons, ih]

private theorem incidenceWalkColors_action {size limit : ℕ} {a b : IncidenceVertex size limit}
    (w : incidence.Walk a b) :
    ((incidenceWalkColors w).map reducedWordPermutation).prod * based b = based a := by
  induction w with
  | nil => simp [incidenceWalkColors]
  | cons first rest ih =>
    simp only [incidenceWalkColors, List.map_cons, List.prod_cons, mul_assoc]
    rw [ih, ← incidenceColor_effect first]

private theorem incidenceWalkColors_chain {size limit : ℕ} {a b : IncidenceVertex size limit}
    (w : incidence.Walk a b) (trail : w.edges.Nodup) :
    (incidenceWalkColors w).IsChain (· ≠ ·) := by
  induction w with
  | nil => exact List.IsChain.nil
  | cons first rest ih =>
    rw [Walk.edges_cons, List.nodup_cons] at trail
    change (incidenceColor first :: incidenceWalkColors rest).IsChain (· ≠ ·)
    refine List.isChain_cons.mpr ⟨?_, ih trail.2⟩
    cases rest with
    | nil => simp [incidenceWalkColors]
    | cons second tail =>
      intro i member same
      have head : incidenceColor second = i := by simpa [incidenceWalkColors] using member
      have returned := incidence_backtrack first second (same.trans head.symm)
      apply trail.1
      rw [Walk.edges_cons]
      refine List.mem_cons.mpr (Or.inl ?_)
      rw [returned]
      exact Sym2.eq_swap

/-- The incidence graph has no cycles of length at most the radius of the word ball. -/
theorem reducedWordSupport_egirth (size limit : ℕ) :
    (limit : ℕ∞) < (pathIncidenceGraph (reducedWordSupport (size := size) (limit := limit))).egirth := by
  apply lt_of_lt_of_le (b := ((limit + 1 : ℕ) : ℕ∞)) (by exact_mod_cast Nat.lt_succ_self limit)
  apply SimpleGraph.le_egirth.mpr
  intro point w cycle
  by_contra! below
  have short : w.length ≤ limit := by exact Nat.le_of_lt_succ (ENat.natCast_lt_natCast.mp below)
  have nonempty : incidenceWalkColors w ≠ [] := by
    intro empty
    have length := incidenceWalkColors_length w
    rw [empty, List.length_nil] at length
    have positive := cycle.three_le_length
    omega
  have action := incidenceWalkColors_action w
  have identity : ((incidenceWalkColors w).map reducedWordPermutation).prod = (1 : ReducedWordGroup size limit) :=
    mul_right_cancel (action.trans (one_mul (based point)).symm)
  exact (reducedWordPermutation_prod_ne_one _ nonempty
    ((incidenceWalkColors_length w).trans_le short) (incidenceWalkColors_chain w cycle.edges_nodup)) identity

end OnlineReachabilityPreservers
