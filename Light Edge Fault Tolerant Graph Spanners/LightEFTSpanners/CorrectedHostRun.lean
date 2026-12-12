import LightEFTSpanners.CorrectedHostProducer

/-! Generate the controller input from lists representing a packing.
Host labels, incidence, equality and finite enumeration come from these
lists, including disconnected forests and isolated vertices. -/
namespace LightEFTSpanners.Raw.Hosts
open SimpleGraph Finset LightSpanners CorrectedRuntime Fair StoredForestHosts
variable {n q : ℕ}

def Good (xs : List (Row n)) (R : SimpleGraph (Fin n)) (f h k s j : ℕ)
    (eps : ℚ) (z : Result n) : Prop :=
  Valid z.rows ∧ z.rows.Sublist xs ∧
  IsEFTSpanner (graph xs) (graph z.rows) (realWeight xs) (introStretch eps k:ℝ) f ∧
  competitiveLightness (graph z.rows) R (realWeight xs) ≤
    2+256*(f:ℝ)*extremalLightness n ((1+(eps:ℝ))*(2*k))/h ∧
  z.calls ≤ xs.length ∧ z.preparation ≤ 2+xs.length*(4*xs.length+10+6*xs.length) ∧
  z.loops ≤ 1+xs.length*(j*(reps n (s+1)*(distanceBudget n+2)+5)+4)

attribute [local instance] Classical.propDecidable

private noncomputable abbrev mathFI (es : Forests n (q+1)) : Fintype (Index es) := inferInstance
private noncomputable abbrev mathDE (es : Forests n (q+1)) : DecidableEq (Index es) := inferInstance

set_option maxHeartbeats 800000 in
private theorem using_indices (xs : List (Row n)) (hv : Valid xs) (f h k s : ℕ)
    (eps : ℚ) (hn : 2 ≤ n) (hbudget : 2*f+h≤q+1) (hf : 2≤f) (hh : 0<h)
    (hk : 0<k) (heps : 0<eps) (solve : Solver n) (hs : oracleOK xs q solve)
    (es : Forests n (q+1))
    (hp : CorrectedVoting.Packing (graph xs) (edgeGraph (solveSeed xs solve).1) (family es))
    (fi : Fintype (Index es)) (di : DecidableEq (Index es)) :
    let _ := fi
    let _ := di
    ∃ R, IsMinimumFTPreserver (graph xs) R (realWeight xs) q ∧
    (tapeLaw (Fin n) (Index es) (reps n (s+1))
      (wordWidth n f s (Index es) (order xs solve).length)
      (order xs solve).length).prob (fun x =>
        let dec := fairRun xs hv solve (indices es) (eligible es) (host es) f h k s eps
        dec.ok x ≠ true ∨ ¬Good xs R f h k s (indices es).length eps (dec.value x)) ≤
      ((n:ℝ)^s)⁻¹ := by
  have hfi : fi = mathFI es := Subsingleton.elim _ _
  have hdi : di = mathDE es := Subsingleton.elim _ _
  subst fi di
  dsimp only
  rw [eligible_eq,host_eq]
  exact fair_conditional_run xs hv q f h k s eps hn hbudget hf hh hk heps solve hs
    (family es) hp (indices es) (indices_univ es)

set_option maxHeartbeats 800000 in
theorem controller_spec (xs : List (Row n)) (hv : Valid xs) (f h k s : ℕ)
    (eps : ℚ) (hn : 2 ≤ n) (hbudget : 2*f+h≤q+1) (hf : 2≤f) (hh : 0<h)
    (hk : 0<k) (heps : 0<eps) (solve : Solver n) (hs : oracleOK xs q solve)
    (es : Forests n (q+1))
    (hp : CorrectedVoting.Packing (graph xs) (edgeGraph (solveSeed xs solve).1) (family es)) :
    let _ := finiteIndex es
    let _ := indexEq es
    ∃ R, IsMinimumFTPreserver (graph xs) R (realWeight xs) q ∧
    (tapeLaw (Fin n) (Index es) (reps n (s+1))
      (wordWidth n f s (Index es) (order xs solve).length)
      (order xs solve).length).prob (fun x =>
        let dec := controller xs hv solve es f h k s eps
        dec.ok x ≠ true ∨ ¬Good xs R f h k s (indices es).length eps (dec.value x)) ≤
      ((n:ℝ)^s)⁻¹ :=
  using_indices xs hv f h k s eps hn hbudget hf hh hk heps solve hs es hp
    (finiteIndex es) (indexEq es)

theorem random_budget (xs : List (Row n)) (solve : Solver n) (es : Forests n (q+1))
    (f s : ℕ) :
    let _ := finiteIndex es
    let B := slotBound n s xs.length ((q+1)*n)
    sourceBits n f s (Index es) (order xs solve).length ≤ B*(B+f+n*(s+1)+1) := by
  let _ := finiteIndex es
  let _ := indexEq es
  have hi : (indices es).toFinset = univ :=
    eq_univ_of_forall fun j => List.mem_toFinset.mpr (indices_all es j)
  have hb := sourceBits_le xs solve f s (indices es) hi
  have h : slotBound n s xs.length (indices es).length ≤ slotBound n s xs.length ((q+1)*n) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (indices_length es))
  apply hb.trans
  exact Nat.mul_le_mul h (by omega)
end LightEFTSpanners.Raw.Hosts
