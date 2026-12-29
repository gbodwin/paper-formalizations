import PublicGoods.LogController
set_option autoImplicit false
noncomputable section
open Set Real
namespace PublicGoods.Scale

/-- A reverse stack of real labels and the loop counter. -/
structure State where
  labels : List ℝ
  left : ℕ

def State.drop (s : State) (l : ℝ) : State := ⟨l :: s.labels,s.left-1⟩

def labels (n : ℕ) : Vec (Fin n) := fun i => (i.val : ℝ)
theorem inj (n : ℕ) : Function.Injective (labels n) := by
  intro i j he
  exact Fin.ext (Nat.cast_injective (R := ℝ) he)

open scoped Classical in
theorem state_update {ι : Type} [Fintype ι] {f : Vec ι} (hf : Function.Injective f)
    {s : State} (h : (active f s.labels).card = s.left)
    (i : active f s.labels) (l : ℝ) (he : l = f i.val) :
    let q := s.drop l
    active f q.labels = (active f s.labels).erase i.val ∧
    (active f q.labels).card = q.left ∧ q.labels.length = s.labels.length + 1 := by
  subst l
  refine ⟨erase_eq hf s.labels i,?_,rfl⟩
  change (active f (f i.val :: s.labels)).card = s.left - 1
  rw [erase_eq hf s.labels i,Finset.card_erase_of_mem i.prop,h]

/-- Fixed locations in solver answer storage. Only three single-real result
slots are ever read by the decision code. Other data remain in place. -/
inductive Slot where | minimum | gain | table | point | label
deriving DecidableEq

def width (n : ℕ) : Slot → ℕ
  | .minimum => 1
  | .gain => n+1
  | .table => n*n
  | .point => n
  | .label => 2

def dest : Op → Option Slot
  | .floor => some .minimum
  | .gain => some .gain
  | .pricesFreeBatch => some .table
  | .logRows => some .point
  | .tie => some .label
  | _ => none

def returned (m : ℕ) (op : Op) := ((dest op).map (width m)).getD 0

theorem dense (m : ℕ) :
    (List.map (returned m) [Op.gain,.branch,.floor,.branch,.pricesFreeBatch,.floor,
      .halve,.logRows,.floor,.tie]).sum = m*m+2*m+6 := by
  simp [returned,dest,width];omega

/-- We count scalar instructions outside optimization. charge may charge
different occurrences differently, so long as each dispatch, register step
or stack operation fits a fixed bound. -/
def scalarCost (charge : ℕ → Op → ℕ) (k : ℕ) : List Op → ℕ
  | [] => 0
  | op :: ops => charge k op + scalarCost charge (k+1) ops

theorem scalarCost_le (charge : ℕ → Op → ℕ) {B : ℕ} (hb : ∀ k op, charge k op ≤ B)
    (ops : List Op) (k : ℕ) : scalarCost charge k ops ≤ B*ops.length := by
  induction ops generalizing k with
  | nil => simp [scalarCost]
  | cons op ops ih =>
    rw [scalarCost,List.length_cons,Nat.mul_add,Nat.mul_one,add_comm]
    exact Nat.add_le_add (ih _) (hb k op)

theorem exponential_constraint {ι : Type} {d : ℝ} (hd : 0 < d) (z : Vec ι) :
    z ∈ window ι d ↔ z ≤ 0 ∧ ∀ i, d*exp (-z i) ≤ 1 := by
  rw [exp_window hd]
  simp only [Real.exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)]

def run {n : ℕ} [NeZero n] (O : Oracle) (E : Economy (Fin n)) {a : Vec (Fin n)}
    (ha : a ∈ Box) := test O E ha (labels n) (inj n)

theorem theorem17 {n : ℕ} [NeZero n] (O : Oracle) (E : Economy (Fin n)) {a : Vec (Fin n)}
    (ha : a ∈ Box) (charge : ℕ → Op → ℕ) {B : ℕ} (hb : ∀ k op, charge k op ≤ B) :
    let r := run O E ha
    (r.answer = true ↔ E.Core a) ∧ calls r.ops ≤ 7*n+2 ∧ r.ops.length ≤ 14*n+6 ∧
    scalarCost charge 0 r.ops ≤ B*(14*n+6) := by
  let r := run O E ha
  have h : r.ops.length ≤ 14*n+6 := by simpa using r.bound
  exact ⟨r.correct,by simpa using r.queries,h,
    (scalarCost_le charge hb _ _).trans (Nat.mul_le_mul_left B h)⟩
end PublicGoods.Scale
