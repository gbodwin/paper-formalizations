import AxisBudget
namespace GraphRegularity.Machine
variable {n w : ℕ} (M : MatrixQ n) (u : DistQ n)

/-- Rewrap an already canonical pair. The validity proof is erased.
No hidden gcd or rational reduction is required. -/
def asRat (c : Cell) {q : ℚ} (h : c = rep q) : ℚ :=
  ⟨c.1,c.2,by rw [h]; exact q.den_nz,by rw [h]; exact q.reduced⟩
theorem asRat_ok {q : ℚ} {c : Cell} (h : c = rep q) : asRat c h = q := by
  subst c; rfl

def block (n w : ℕ) := adjOps n*scalarTime w + 2
def wordStage (n w : ℕ) :=
  block n w + 2*n*block n w + (2*n+1)*(2*n*block n w)

/-- The second field is an upper charge per coordinate expression.
A block includes room for both numerator comparisons. -/
def changeAxis (w : ℕ) (x y : VecQ n) (z : Bool)
    (h : ∀ i, WordCorrect n w (adjust M u x y z i)) : Timed (VecQ n) :=
  (fun i => asRat (Expr.run w (adjust M u x y z i)).1 (h i).1,2*n*block n w)

theorem change_ok (x y : VecQ n) (z : Bool)
    (h : ∀ i, WordCorrect n w (adjust M u x y z i)) :
    (changeAxis M u w x y z h).1 = project M u x y z ∧
    ∀ i, (Expr.run w (adjust M u x y z i)).2 + 2 ≤ block n w := by
  constructor
  · simp only [changeAxis,asRat_ok]; rfl
  · intro i; exact Nat.add_le_add_right (h i).2 _

def partner (w : ℕ) (x : VecQ n) (l : List (VecQ n)) :=
  l.find? fun y => decide ((Expr.run w (sym M u x y)).1.1 ≠ 0)

theorem partner_eq (x : VecQ n) (l : List (VecQ n))
    (h : ∀ y ∈ l, WordCorrect n w (sym M u x y)) :
    partner M u w x l = (probe M u x l).1 ∧
    ∀ y ∈ l, (Expr.run w (sym M u x y)).2 + 1 ≤ block n w := by
  refine ⟨?_,fun y hy => Nat.add_le_add (h y hy).2 (by decide : 1 ≤ 2)⟩
  unfold partner
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [List.find?_cons,probe,(h y (by simp)).1]
    have g := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    by_cases he : (sym M u x y).value = 0 <;> simp [rep,Ne,Rat.num_eq_zero,he]
    simpa [Ne] using g

def changed (w : ℕ) (x : VecQ n) (l : List (VecQ n))
    (h : ∀ y ∈ l, ∀ i, WordCorrect n w (adjust M u x y false i)) : List (VecQ n) :=
  freezeRows (l.attach.map fun (y : {y // y ∈ l}) => (changeAxis M u w x y.val false (h y.val y.property)).1)

theorem changed_eq (x : VecQ n) (l : List (VecQ n))
    (h : ∀ y ∈ l, ∀ i, WordCorrect n w (adjust M u x y false i)) :
    changed M u w x l h = l.map (fun y => project M u x y false) := by
  unfold changed
  rw [freeze_eq,List.map_subtype (g := fun y => project M u x y false)
    (fun y hy => (change_ok M u x y false (h y hy)).1),List.unattach_attach]

/-- During execution the only arithmetic comparisons inspect sign and zero
on the numerator. The other branch conditions below are erased proofs. -/
def walkWords (w : ℕ) : (k : ℕ) → (l : List (VecQ n)) →
    ready M u w k l → {a : Option (VecQ n) // a = (eliminate M u k l).1}
  | 0,_,_ => ⟨none,rfl⟩
  | _+1,[],_ => ⟨none,rfl⟩
  | k+1,x::l,h => by
    rw [ready] at h
    have en := (h.1 x (by simp)).1.1
    let q := (Expr.run w (equation M u x x)).1.1
    have eq : q = (equation M u x x).value.num := congrArg Prod.fst en
    exact if neg : q < 0 then
      ⟨some x, by rw [eliminate,ite_eq_left (Rat.num_neg.mp (eq ▸ neg : (equation M u x x).value.num < 0))]⟩
    else by
      have hn : ¬(equation M u x x).value < 0 := by rwa [← Rat.num_neg,← eq]
      exact if zero : q = 0 then by
        have hz : (equation M u x x).value = 0 := by rwa [← Rat.num_eq_zero,← eq]
        have ep := (partner_eq M u (w := w) x l (fun y hy =>
          (h.1 y (List.mem_cons_of_mem _ hy)).2.1)).1
        match hp : partner M u w x l with
        | none =>
          let r := walkWords w k l (h.2.1 hz)
          exact ⟨r.val,by rw [eliminate,ite_eq_right hn,ite_eq_left hz]; dsimp only; rw [← ep,hp]; exact r.property⟩
        | some y =>
          have hy : y ∈ l := List.mem_of_find?_eq_some hp
          let f := (h.1 y (List.mem_cons_of_mem _ hy)).2.2 true
          exact ⟨(lastRow (changeAxis M u w x y true f).1),by
            rw [eliminate,ite_eq_right hn,ite_eq_left hz]; dsimp only; rw [← ep,hp,(change_ok M u x y true f).1]⟩
      else by
        have hz : (equation M u x x).value ≠ 0 := by rwa [Ne,← Rat.num_eq_zero,← eq]
        let f := fun y hy => (h.1 y (List.mem_cons_of_mem _ hy)).2.2 false
        let r := walkWords w k (changed M u w x l f) (by rw [changed_eq (w := w) M u x l f]; exact h.2.2 hz)
        exact ⟨r.val,by rw [eliminate,ite_eq_right hn,ite_eq_right hz,r.property,changed_eq,freeze_eq]⟩

end GraphRegularity.Machine
