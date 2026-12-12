import DirectedFlowCutGap.StoredCountPolynomial
import DirectedFlowCutGap.StoredResidualLaw

/-! The two numbers driving bounded rejection are read off the addressed
counting run. Use the output tape and payload words actually returned. -/
namespace DirectedFlowCutGap.StoredCountDraw
open BinaryArithmetic BinaryFamilyAccess Polynomial
open StoredCountExecution (measure measure_spec)
open StoredCountRead (Counts)
open StoredFamilyDraw (pick)
open StoredFamilyPolynomial (size)

theorem positive_bound {xs : List Bits} (pos : 0 < xs.length) {source : Bits} {out : Counts}
    (found : (measure xs source).1 = some out) : 0 < value out.bound := by
  have eq := Option.some.inj (found.symm.trans (measure_spec xs source).1)
  rw [eq]
  exact (value_bits xs.length).symm ▸ pos

def draw (xs : List Bits) (positive : 0 < xs.length) (tape : Bits) :
    Option (DefaultDrawProjection.Result Bits) × ℕ :=
  let counts := measure xs tape
  match h : counts.1 with
  | none => (none,counts.2+8)
  | some result =>
    let selected := pick xs result.bound (positive_bound positive h) result.fuel result.source
    (selected.1,counts.2+selected.2+8)

attribute [local irreducible] StoredCountExecution.measure pick in
theorem formula (xs : List Bits) (pos : 0 < xs.length) (tape : Bits) :
    let selected := pick xs xs.length.bits (by rw [value_bits]; exact pos) xs.length.size.bits tape
    draw xs pos tape = (selected.1,(measure xs tape).2+selected.2+8) := by
  unfold draw
  dsimp only
  split
  · rename_i bad
    rw [(measure_spec xs tape).1] at bad
    contradiction
  · rename_i got ran
    have eq := Option.some.inj (ran.symm.trans (measure_spec xs tape).1)
    subst got
    rfl

attribute [local irreducible] StoredCountExecution.measure pick count in
theorem compare_draw (xs : List Bits) (pos : 0 < xs.length) (tape : Bits) :
    (draw xs pos tape).1 = (StoredFamilyDraw.draw xs pos tape).1 ∧
    (draw xs pos tape).2 ≤ (measure xs tape).2+(StoredFamilyDraw.draw xs pos tape).2+8 := by
  have len : (count xs [] 0).1 = xs.length.bits := by
    rw [count_value,show value [] = 0 by rfl,Nat.zero_add]
  have fuel : (count (count xs [] 0).1 [] 0).1 = xs.length.size.bits := by
    rw [count_value,show value [] = 0 by rfl,Nat.zero_add,BinaryFamilyDraw.count_size]
  rw [formula]
  simp only [StoredFamilyDraw.draw,fuel]
  simp only [len]
  exact ⟨trivial,by omega⟩

theorem draw_eq (xs : List Bits) (pos : 0 < xs.length) (tape : Bits) :
    (draw xs pos tape).1 = (MeasuredDefaultFamilySampler.draw xs pos tape).1 :=
  (compare_draw xs pos tape).1.trans (StoredFamilyDraw.draw_eq xs pos tape)

theorem draw_polynomial : ∃ p : Polynomial ℕ, ∀ (xs : List Bits) (pos : 0 < xs.length) (tape : Bits),
    (draw xs pos tape).2 ≤ p.eval (size xs) := by
  obtain ⟨p,countPaid⟩ := StoredCountPolynomial.polynomial
  obtain ⟨q,prior⟩ := StoredFamilyDraw.draw_polynomial
  refine ⟨p+q+8,fun xs pos tape => ?_⟩
  rw [eval_add,eval_add,eval_ofNat]
  exact (compare_draw xs pos tape).2.trans (Nat.add_le_add_right (Nat.add_le_add
    (countPaid xs tape) (prior xs pos tape)) 8)

end DirectedFlowCutGap.StoredCountDraw
