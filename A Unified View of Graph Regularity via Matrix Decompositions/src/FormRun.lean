import WordExpressions
namespace GraphRegularity.Machine
open Cost Expr Algorithmic Algorithmic.Quad
variable {n b : ℕ}

def collect (f : Fin n → Expr) := Expr.sum ((List.finRange n).map f)

theorem collected (f : Fin n → Expr) :
    (collect f).value = ∑ i, (f i).value := by
  rw [collect,sum_value,List.map_map,← List.sum_toFinset _ (List.nodup_finRange n),
    List.toFinset_finRange]
  rfl

theorem collectBudget {k : ℕ} (f : Fin n → Expr)
    (h : ∀ i, Small b (f i) ∧ (f i).ops ≤ k) :
    Small b (collect f) ∧ (collect f).ops ≤ n*(k+1) := by
  have g := sum_bound (b := b) (k := k) ((List.finRange n).map f) (fun _ he => by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    exact h i)
  simpa only [collect,List.length_map,List.length_finRange] using g

abbrev MatrixQ (n : ℕ) := Fin n × Fin n → ℚ
abbrev VecQ (n : ℕ) := Bool × Fin n → ℚ
variable (M : MatrixQ n) (u : Fin n → ℚ) (x y : VecQ n)

def term (i : Fin n) :=
  binary .mul (.lit (u i)) (binary .plus
    (binary .mul (.lit (x (true,i))) (.lit (y (true,i))))
    (binary .mul (.lit (x (false,i))) (.lit (y (false,i)))))

def mix (i j : Fin n) :=
  binary .mul (binary .mul (.lit (M (i,j))) (.lit (x (true,i)))) (.lit (y (false,j)))

def equation := binary .minus (collect (term u x y)) (collect fun i => collect (mix M x y i))

def pack {I : Type} (f : I → ℚ) : I → ℝ := fun i => f i

theorem equation_eq :
    ((equation M u x y).value:ℝ) = pair (pack M) (pack u) (pack x) (pack y) := by
  simp only [equation,Expr.value,eval,collected,term,mix,pair,pack,Rat.cast_sum,
    Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Fintype.sum_prod_type]

def pairOps (n : ℕ) := n*5+n*(n*3+1)+1

theorem equation_size (hm : ∀ p, Bits b (M p:ℝ)) (hu : ∀ i, Bits b (u i:ℝ))
    (hx : ∀ i, Bits b (x i:ℝ)) (hy : ∀ i, Bits b (y i:ℝ)) :
    Small b (equation M u x y) ∧ (equation M u x y).ops ≤ pairOps n := by
  obtain ⟨a,s⟩ := collectBudget (term u x y) (k := 4) (b := b) (fun i =>
    ⟨⟨hu i,⟨hx _,hy _⟩,⟨hx _,hy _⟩⟩,le_rfl⟩)
  obtain ⟨c,t⟩ := collectBudget (fun i => collect (mix M x y i)) (k := n*3) (b := b)
    (fun i => collectBudget _ (k := 2) (fun j => ⟨⟨⟨hm _,hx _⟩,hy _⟩,le_rfl⟩))
  exact ⟨⟨a,c⟩,Nat.add_le_add_right (Nat.add_le_add s t) _⟩

def sym := binary .plus (equation M u x y) (equation M u y x)

def shift (zero : Bool) :=
  let q := equation M u x x
  let B := sym M u x y
  if zero then
    binary .div (.binary .minus (.lit 0) (.binary .plus (equation M u y y) (.lit 1))) B
  else binary .div (.binary .minus (.lit 0) B) (.binary .plus q q)

def adjust (zero : Bool) (i : Bool × Fin n) :=
  binary .plus (.lit (y i)) (.binary .mul (shift M u x y zero) (.lit (x i)))

/-- Buffer a fully applied array before returning a function. A function
returning a function can otherwise be eta-expanded by the compiler. -/
@[noinline] def rowArray (f : VecQ n) :=
  Vector.ofFn (fun i => (f (true,i),f (false,i)))

def rowView (z : Vector (ℚ × ℚ) n) : VecQ n :=
  fun p => if p.1 then (z[p.2]).1 else (z[p.2]).2

theorem row_eq (f : VecQ n) : rowView (rowArray f) = f := by
  funext ⟨i,j⟩; cases i <;> simp [rowView,rowArray]

@[noinline] def freezeRows (l : List (VecQ n)) := (l.map rowArray).map rowView

theorem freeze_eq (l : List (VecQ n)) : freezeRows l = l := by
  simp [freezeRows,Function.comp_def,row_eq]

def lastRow (x : VecQ n) := some (rowView (rowArray x))
theorem lastRow_eq (x : VecQ n) : lastRow x = some x := by rw [lastRow,row_eq]

def project (zero : Bool) : VecQ n := fun i => (adjust M u x y zero i).value

theorem sym_eq : ((sym M u x y).value:ℝ) = (form (pack M) (pack u)).B (pack x) (pack y) := by
  rw [sym,Expr.value,eval,Rat.cast_add,equation_eq,equation_eq]; rfl

theorem project_eq :
    pack (project M u x y false) = (form (pack M) (pack u)).project (pack x) (pack y) := by
  funext i
  unfold project
  rw [Pivot.Form.project,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  change ((adjust M u x y false i).value:ℝ) = _
  simp only [adjust,shift,Bool.false_eq_true,↓reduceIte,Expr.value,eval,
    Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_neg,Rat.cast_ofNat,equation_eq,sym_eq,zero_sub,← two_mul]
  rfl

theorem project_zero :
    let a := form (pack M) (pack u)
    pack (project M u x y true) = pack y + (-(a.q (pack y)+1)/a.B (pack x) (pack y)) • pack x := by
  intro a
  funext i
  unfold project
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  change ((adjust M u x y true i).value:ℝ) = _
  simp only [adjust,shift,↓reduceIte,Expr.value,eval,
    Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_neg,Rat.cast_one,equation_eq,sym_eq,zero_sub]
  rfl

def adjOps (n : ℕ) := 4*pairOps n + 6

theorem adjustment (hm : ∀ p, Bits b (M p:ℝ)) (hu : ∀ i, Bits b (u i:ℝ))
    (hx : ∀ i, Bits b (x i:ℝ)) (hy : ∀ i, Bits b (y i:ℝ)) (z : Bool) (i : Bool × Fin n) :
    Small b (adjust M u x y z i) ∧ (adjust M u x y z i).ops ≤ adjOps n := by
  obtain ⟨a,s⟩ := equation_size M u x y hm hu hx hy
  obtain ⟨c,t⟩ := equation_size M u y x hm hu hy hx
  obtain ⟨e,r⟩ := equation_size M u x x hm hu hx hx
  obtain ⟨g,v⟩ := equation_size M u y y hm hu hy hy
  have z0 : Small b (.lit 0) := by change Bits b ((0:ℚ):ℝ); rw [Rat.cast_zero]; exact Bits.zero
  have z1 : Small b (.lit 1) := by change Bits b ((1:ℚ):ℝ); rw [Rat.cast_one]; exact Bits.one
  constructor
  · refine ⟨hy i,?_,hx i⟩
    cases z
    · exact ⟨⟨z0,a,c⟩,e,e⟩
    · exact ⟨⟨z0,g,z1⟩,a,c⟩
  · cases z <;> simp only [adjust,shift,sym,ops,adjOps,Bool.false_eq_true,↓reduceIte] <;> omega

def precision (n b : ℕ) := Expr.width (adjOps n) b + 1

theorem word_adjustment (hm : ∀ p, Bits b (M p:ℝ)) (hu : ∀ i, Bits b (u i:ℝ))
    (hx : ∀ i, Bits b (x i:ℝ)) (hy : ∀ i, Bits b (y i:ℝ)) (z : Bool) (i : Bool × Fin n) :
    let t := Expr.run (precision n b) (adjust M u x y z i)
    t.1 = rep (project M u x y z i) ∧ t.2 ≤ adjOps n * scalarTime (precision n b) := by
  obtain ⟨h,k⟩ := adjustment M u x y hm hu hx hy z i
  obtain ⟨e,l⟩ := run_ok h (w := Expr.width (adjOps n) b) (by unfold Expr.width; gcongr)
  rw [project]
  exact ⟨e,l.trans (Nat.mul_le_mul_right _ k)⟩

end GraphRegularity.Machine
