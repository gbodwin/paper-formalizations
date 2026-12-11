import DirectedFlowCutGap.MachineAddressedProjectionRows

/-! Addressed normalized multiplication and subtraction for the stored
signed fields assembled before a factor trial. -/
namespace DirectedFlowCutGap.MachineAddressedSignedFields

open BinaryArithmetic (value)
open BinaryRational (StoredBounded)
open MeasuredSignedRational (SignedFraction)
open MeasuredRationalRows (Row)
open MachineCanonicalWordArithmetic (product product_spec productBudget productBudget_mono)

private def rawProduct (a b : SignedFraction) : SignedFraction × ℕ :=
  let num := product a.fields.num b.fields.num
  let den := product a.fields.den b.fields.den
  let magnitude : BinaryRational.Fraction := ⟨num.1,den.1,by
    change 0 < value (product a.fields.den b.fields.den).1
    rw [(product_spec _ _).1,(BinaryArithmetic.canonical_values _ _).2.1]
    exact Nat.mul_pos a.fields.den_pos b.fields.den_pos⟩
  (⟨a.negative != b.negative,magnitude⟩,num.2+den.2+8)

private theorem rawProduct_words (a b : SignedFraction) :
    (rawProduct a b).1.fields = (BinaryRational.mul a.fields b.fields).1 := by
  simp only [rawProduct,BinaryRational.mul,(product_spec _ _).1]

def multiply (a b : SignedFraction) : SignedFraction × ℕ :=
  let still := rawProduct a b
  let reduced := MachineSignedRationalNormalize.reduce still.1
  (reduced.1,still.2+reduced.2+2)

theorem multiply_words (a b : SignedFraction) : (multiply a b).1 = (MeasuredSignedRational.mul a b).1 := by
  change (MachineSignedRationalNormalize.reduce (rawProduct a b).1).1 =
    (MeasuredSignedRational.reduce ⟨a.negative != b.negative,(BinaryRational.mul a.fields b.fields).1⟩).1
  rw [MachineSignedRationalNormalize.reduce_words]
  have fields := rawProduct_words a b
  have same : (rawProduct a b).1 = ⟨a.negative != b.negative,(BinaryRational.mul a.fields b.fields).1⟩ := by
    change (⟨_,(rawProduct a b).1.fields⟩ : SignedFraction) = _
    rw [fields]
  rw [same]

def multiplyBudget (width : ℕ) : ℕ :=
  2*productBudget (2*width)+MachineRationalNormalize.budget (3*width+2)+10

theorem multiply_bounds {a b : SignedFraction} {width : ℕ}
    (aFit : StoredBounded a.fields width) (bFit : StoredBounded b.fields width) :
    StoredBounded (multiply a b).1.fields (3*width+2) ∧ (multiply a b).2 ≤ multiplyBudget width := by
  have oldFit := (MeasuredSignedRational.mul_bounds aFit bFit).1
  have decodeBound (q : BinaryRational.Fraction) (fit : StoredBounded q width) :
      (BinaryRational.decode q).Bounded width :=
    ⟨(BinaryArithmetic.value_lt q.num).le.trans (Nat.pow_le_pow_right (by decide) fit.1),
      (BinaryArithmetic.value_lt q.den).le.trans (Nat.pow_le_pow_right (by decide) fit.2)⟩
  let raw := rawProduct a b
  have rawFit : StoredBounded raw.1.fields (3*width+2) := by
    change StoredBounded (rawProduct a b).1.fields _
    rw [rawProduct_words]
    exact BinaryFractionalWalkBounds.stored_mono
      (BinaryRational.mul_stored_bounded (decodeBound a.fields aFit) (decodeBound b.fields bFit)) (by omega)
  have normal := (MachineSignedRationalNormalize.reduce_paid (q:=raw.1) rawFit).2
  have num := (product_spec a.fields.num b.fields.num).2.trans
    (productBudget_mono (by simpa only [Nat.two_mul] using Nat.add_le_add aFit.1 bFit.1 :
      a.fields.num.length+b.fields.num.length ≤ 2*width))
  have den := (product_spec a.fields.den b.fields.den).2.trans
    (productBudget_mono (by simpa only [Nat.two_mul] using Nat.add_le_add aFit.2 bFit.2 :
      a.fields.den.length+b.fields.den.length ≤ 2*width))
  refine ⟨?_,?_⟩
  · rw [multiply_words]
    exact oldFit
  · change (product a.fields.num b.fields.num).2+(product a.fields.den b.fields.den).2+8+
      (MachineSignedRationalNormalize.reduce raw.1).2+2 ≤ _
    unfold multiplyBudget
    omega

def difference (a b : SignedFraction) : SignedFraction × ℕ :=
  let reached := MachineNormalizedProjectionRows.differenceUsing MachineAddressedProjectionRows.raw
    (⟨#v[],a⟩ : Row 0) ⟨#v[],b⟩
  (reached.1.constant,reached.2)

theorem difference_words (a b : SignedFraction) : (difference a b).1 = (MeasuredSignedRational.sub a b).1 := by
  change (MachineNormalizedProjectionRows.differenceUsing MachineAddressedProjectionRows.raw
    (⟨#v[],a⟩ : Row 0) ⟨#v[],b⟩).1.constant = _
  rw [MachineNormalizedProjectionRows.differenceUsing_words]
  rfl

def differenceBudget (width : ℕ) : ℕ :=
  MachineNormalizedProjectionRows.stepBudgetUsing MachineAddressedProjectionRows.raw width

theorem difference_bounds {a b : SignedFraction} {width : ℕ}
    (aFit : StoredBounded a.fields width) (bFit : StoredBounded b.fields width) :
    StoredBounded (difference a b).1.fields (3*width+2) ∧ (difference a b).2 ≤ differenceBudget width := by
  let left : Row 0 := ⟨#v[],a⟩
  let right : Row 0 := ⟨#v[],b⟩
  have aRow : left.Fits width := ⟨aFit,fun i => (Fin.elim0 i : False).elim⟩
  have bRow : right.Fits width := ⟨bFit,fun i => (Fin.elim0 i : False).elim⟩
  obtain ⟨stored,fee⟩ := MachineNormalizedProjectionRows.differenceUsing_bounds MachineAddressedProjectionRows.raw aRow bRow
  exact ⟨stored.1, by simpa only [differenceBudget,Nat.zero_add,Nat.one_mul,left,right,difference] using fee⟩

end DirectedFlowCutGap.MachineAddressedSignedFields
