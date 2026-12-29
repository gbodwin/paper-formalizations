import FormRun
namespace GraphRegularity.Machine
open Cost Algorithmic Algorithmic.Quad
variable {n : ℕ} (M : MatrixQ n) (u : Fin n → ℚ)
def probe (x : VecQ n) : List (VecQ n) → Timed (Option (VecQ n))
  | [] => (none,0)
  | y::l =>
    if (sym M u x y).value ≠ 0 then (some y,1)
    else
      let t := probe x l
      (t.1,t.2+1)

theorem probe_le (x : VecQ n) (l : List (VecQ n)) :
    (probe M u x l).2 ≤ l.length := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons y l ih =>
    rw [probe,List.length_cons]; split
    · exact Nat.succ_pos _
    · exact Nat.succ_le_succ ih

theorem probe_eq (x : VecQ n) (l : List (VecQ n)) :
    (probe M u x l).1.map pack = (l.map pack).find?
      (fun y => decide ((form (pack M) (pack u)).B (pack x) y ≠ 0)) := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [probe,List.map_cons,List.find?_cons,← sym_eq]
    split <;> simp_all

def compareOps (n : ℕ) := 2*pairOps n+2
def projectOps (n : ℕ) := 2*n*adjOps n

/-- Quadratic test on a supplied ordered list. Count the full coordinate
expressions for every change of axis. In the coupled-zero branch count
only the comparisons made before the first nonorthogonal partner. -/
def eliminate : ℕ → List (VecQ n) → Timed (Option (VecQ n))
  | 0,_ => (none,0)
  | _+1,[] => (none,0)
  | k+1,x::l =>
    let q := (equation M u x x).value
    if q < 0 then (some x,pairOps n+1)
    else if q = 0 then
      let h := probe M u x l
      let t := pairOps n+2+h.2*compareOps n
      match h.1 with
      | none =>
        let v := eliminate k l
        (v.1,t+v.2)
      | some y => (lastRow (project M u x y true),t+projectOps n)
    else
      let v := eliminate k (freezeRows (l.map (fun y => project M u x y false)))
      (v.1,pairOps n+2+l.length*projectOps n+v.2)

theorem eliminate_eq (k : ℕ) (l : List (VecQ n)) :
    (eliminate M u k l).1.map pack =
      (form (pack M) (pack u)).test k (l.map pack) := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    cases l with
    | nil => rfl
    | cons x l =>
      have f : (form (pack M) (pack u)).q (pack x) = ((equation M u x x).value:ℝ) :=
        (equation_eq _ _ _ _).symm
      rw [eliminate,List.map_cons,Pivot.Form.test,f]
      simp only [lastRow_eq,freeze_eq,Rat.cast_lt_zero,Rat.cast_eq_zero]
      split
      · rfl
      split
      · rw [← probe_eq]
        cases (probe M u x l).1 with
        | none => exact ih _
        | some y => exact congrArg some (project_zero M u x y)
      · dsimp only
        rw [ih,List.map_map,List.map_map]
        simp only [Function.comp_def,project_eq]

def stage (n : ℕ) :=
  pairOps n+2+2*n*compareOps n+(2*n+1)*projectOps n

theorem eliminate_le (k : ℕ) (l : List (VecQ n)) (hl : l.length ≤ 2*n) :
    (eliminate M u k l).2 ≤ k * stage n := by
  induction k generalizing l with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    cases l with
    | nil => exact Nat.zero_le _
    | cons x l =>
      rw [List.length_cons] at hl
      have t := ih l (by omega)
      have v := ih (l.map (fun y => project M u x y false)) (by rw [List.length_map]; omega)
      have f := Nat.mul_le_mul_right (compareOps n) ((probe_le M u x l).trans
        (show l.length ≤ 2*n by omega))
      have g := Nat.mul_le_mul_right (projectOps n) (show l.length ≤ 2*n by omega)
      rw [eliminate,Nat.succ_mul,stage,Nat.succ_mul (2*n)]
      simp only [stage,Nat.succ_mul (2*n)] at t v
      simp only [freeze_eq]
      split
      · omega
      split
      · split <;> omega
      · dsimp only; omega

def unitVec (i : Bool × Fin n) : VecQ n := fun j => if j = i then 1 else 0
def order (n : ℕ) :=
  (List.finRange n).map (Prod.mk true) ++ (List.finRange n).map (Prod.mk false)

theorem ord_len : (order n).length = 2*n := by simp [order,two_mul]
theorem ord_mem (p : Bool × Fin n) : p ∈ order n := by
  rcases p with ⟨b,i⟩; cases b <;> simp [order]
theorem ord_nodup : (order n).Nodup := by
  apply List.nodup_append.mpr
  exact ⟨(List.nodup_finRange n).map (by intro i j h; exact (Prod.mk.inj h).2),
    (List.nodup_finRange n).map (by intro i j h; exact (Prod.mk.inj h).2),
    by intro p hp; simp at hp; obtain ⟨j,rfl⟩ := hp; simp⟩

def decideForm := eliminate M u (2*n) ((order n).map unitVec)

theorem unit_cast (i : Bool × Fin n) : pack (unitVec i) = axis i := by
  funext j; rw [delta]; simp [pack,unitVec,apply_ite Rat.cast]

theorem decision :
    (decideForm M u).2 ≤ 2*n*stage n ∧
    match (decideForm M u).1 with
    | some x => (form (pack M) (pack u)).q (pack x) < 0
    | none => ∀ x, 0 ≤ (form (pack M) (pack u)).q x := by
  have e : ((order n).map unitVec).length ≤ 2*n := by rw [List.length_map,ord_len]
  refine ⟨eliminate_le _ _ _ _ e,?_⟩
  let l := ((order n).map unitVec).map pack
  let a := form (pack M) (pack u)
  have h := a.correct (2*n) l (by rw [show l = _ from rfl,List.length_map]; exact e)
  have g : (decideForm M u).1.map pack = a.test (2*n) l := eliminate_eq _ _ _ _
  rw [← g] at h
  cases he : (decideForm M u).1 <;> rw [he] at h
  · intro x
    apply h x
    rw [← (Pi.basisFun ℝ (Bool × Fin n)).sum_repr x]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    apply Submodule.subset_span
    exact List.mem_map.mpr ⟨unitVec i,List.mem_map.mpr ⟨i,ord_mem _,rfl⟩,unit_cast _⟩
  · exact h

end GraphRegularity.Machine
