import RefineRunTags

open Finset
namespace GraphRegularity.RefineRun
open GraphRegularity.Uniform
variable {V : Type} [Fintype V] {A : Table V} {G : Graph V}

def tolerance (A : Table V) (a C ε : ℚ) : Measured ℚ :=
  let all := addUp (load A)
  let diag := addUp (fun i => load A (i,i))
  let w := binary (· / ·) (binary (· + ·) all diag) (2,0)
  let t := binary (· * ·) (binary (· * ·) (4,0) (a,0)) (ε,0)
  binary (· * ·) t (binary (· * ·) (C,0) w)

def padding (η : ℚ) (m : ℕ) : Measured ℚ :=
  binary (· / ·) (η,0) (m,1)

theorem tolerance_eq (hg : lift A = G.adj) (a C ε : ℚ) :
    ((tolerance A a C ε).1:ℝ) = Calibration.tolerance G a C ε := by
  simp [tolerance,Calibration.tolerance,Calibration.W,Calibrated.weight,← hg,total,
    binary,addUp,load,lift,Prod.fst_sum]

theorem tolerance_cost (A : Table V) (a C ε : ℚ) :
    (tolerance A a C ε).2 = let m := Fintype.card V; m*m*2 + m*2 + 6 := by
  simp [tolerance,binary,addUp,load,Prod.snd_sum]
  ring

theorem padding_eq (η : ℚ) :
    ((padding η (Fintype.card V)).1:ℝ) = pad V η := by
  simp [padding,binary,pad]

theorem padding_cost (η : ℚ) (m : ℕ) : (padding η m).2 = 2 := rfl

variable [Nonempty V]
theorem padding_pos {η : ℚ} (h : 0 < η) : 0 < (padding η (Fintype.card V)).1 := by
  apply Rat.cast_pos (K:=ℝ) |>.mp
  rw [padding_eq]
  exact pad_pos (Rat.cast_pos.mpr h)

/-- Sum of the measured stage charges on the specification's sequence of
occupied states, with T per local primitive and U per oracle invocation.
State indexing, round selection and output serialization are separate. -/
noncomputable def schedule (G : Graph V) (Q : Mat V → Cut V) (s : Bool) (η : ℝ)
    (k T U : ℕ) :=
  let m := Fintype.card V
  if 0 < k ∧ 0 < η then
    if k < m then
      if s then ∑ i ∈ range k,
        let l := Fintype.card (iterate G (pad V η) Q i).J
        (T * sc m l 0 + U * (l*l))
      else k * (T * wc m 0 + U)
    else 0
  else 0

theorem weak_total (G : Graph V) (Q : Mat V → Cut V) (η : ℝ) (k T U : ℕ) :
    let m := Fintype.card V
    schedule G Q false η k T U ≤ m * (T * (4 * Cost.Block.ops m 1) + U) := by
  intro m
  unfold schedule
  dsimp only
  split
  · split
    · rename_i hk
      simp only [Bool.false_eq_true,ite_false]
      have h := wc_bound m 0
      rw [add_zero] at h
      exact Nat.mul_le_mul hk.le (Nat.add_le_add_right (Nat.mul_le_mul_left T h) _)
    · exact Nat.zero_le _
  · exact Nat.zero_le _

theorem strong_total (G : Graph V) (Q : Mat V → Cut V) (η : ℝ) (k T U : ℕ) :
    let m := Fintype.card V
    schedule G Q true η k T U ≤ (T*4)*(m*Cost.Block.ops m m) + U*m^3 := by
  intro m
  apply le_trans _ (Cost.Block.work G Q η k (T*4) U)
  unfold schedule Cost.Block.stages requests
  dsimp only
  split
  · split
    · simp only [ite_true,Fintype.card_prod,mul_sum,← sum_add_distrib]
      apply sum_le_sum
      intro i _
      apply Nat.add_le_add_right
      rw [Nat.mul_assoc]
      simpa using Nat.mul_le_mul_left T (sc_bound m
        (Fintype.card (iterate G (pad V η) Q i).J) 0)
    · exact Nat.zero_le _
  · exact Nat.zero_le _

end GraphRegularity.RefineRun
