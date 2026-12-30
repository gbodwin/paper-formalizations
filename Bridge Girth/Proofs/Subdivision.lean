import EndsCost
set_option autoImplicit false
namespace Bridge.Clean.Time.Nest
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {b h : Nat} {q t : P} {x y : V}

noncomputable def place (s : Rows P V) (E : Edge P V) (q : P) (x : V) :=
  pos s (along E) (q,x)

theorem room (D : Data E s ps vs) (m : inc s q x) :
    place s E q x < vs.length := by
  apply Nat.lt_of_lt_of_le _ (D.rowBound q)
  exact strict (P := fun z => along E z (q,x)) (Q := fun z => z.1=q)
    (fun _ _ u => u.1) (a := (q,x)) m (fun e => D.sys.irr e.2) rfl

theorem advance (D : Data E s ps vs) (e : E q x y) :
    place s E q x < place s E q y :=
  (rowSide D.sys).earlier (x := (q,x)) (y := (q,y)) (D.sys.support e).1 ⟨rfl,e⟩

theorem splitAt (R : Nat → Prop) (ph : 0 < h) (r : R h) :
    ∃ j, j < h ∧ R (j+1) ∧ (j=0 ∨ ¬ R j) := by
  induction h with
  | zero => omega
  | succ h ih =>
    by_cases z : h=0
    · exact ⟨h,by omega,r,.inl z⟩
    by_cases a : R h
    · obtain ⟨j,l,f,g⟩ := ih (by omega) a
      exact ⟨j,by omega,f,g⟩
    exact ⟨h,by omega,r,.inr a⟩

noncomputable def block (s : Rows P V) (E : Edge P V) (b : Nat) (q : P) (j : Nat) (x : V) :=
  place s E q x / b^j

def together (s : Rows P V) (E : Edge P V) (b : Nat) (q t : P) (j : Nat) :=
  ∀ x y, joint s q t x → joint s q t y → block s E b q j x = block s E b q j y

theorem blockEq {j : Nat} (g : together s E b q t (j+1))
    (m : joint s q t x) (n : joint s q t y)
    (eq : block s E b q j x % b = block s E b q j y % b) :
    block s E b q j x = block s E b q j y := by
  have same : block s E b q j x / b = block s E b q j y / b := by
    simp only [block,Nat.div_div_eq_div_mul,← Nat.pow_succ]
    exact g _ _ m n
  have id := Nat.div_add_mod (block s E b q j x) b
  rw [same,eq,Nat.div_add_mod] at id
  exact id.symm

theorem divide (D : Data E s ps vs) (ph : 0<h) (pb : 0<b) (max : vs.length ≤ b^h) :
    Nonempty (Levels s E A b h) := by
  have proof : ∀ q t : P, ∃ j, j < h ∧ together s E b q t (j+1) ∧
      (j=0 ∨ ¬ together s E b q t j) := by
    intro q t
    apply splitAt _ ph
    intro x y l r
    exact (Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (room D l.1) max)).trans
      (Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (room D r.1) max)).symm
  let j := fun q t => Classical.choose (proof q t)
  have spec : ∀ q t, j q t < h ∧ together s E b q t (j q t+1) ∧
      (j q t=0 ∨ ¬ together s E b q t (j q t)) :=
    fun q t => Classical.choose_spec (proof q t)
  refine ⟨⟨j,fun q t x => block s E b q (j q t) x % b,fun q t _ _ _ => (spec q t).1,
    fun _ _ _ _ _ => Nat.mod_lt _ pb,?_⟩⟩
  intro q a t x u v _ _ tx B l r encl _ same
  obtain ⟨lu,rv,ux,_⟩ := B
  have top := (spec q t).2.1
  have left := blockEq top lu tx l
  have right := blockEq top rv tx r
  have constant : ∀ y, joint s q a y → block s E b q (j q t) y = block s E b q (j q t) x := by
    intro y m
    obtain ⟨e,f⟩ := encl y m
    exact Nat.le_antisymm (Nat.le_trans (Nat.div_le_div_right (Nat.le_of_lt (advance D f)))
      (Nat.le_of_eq right)) (Nat.le_trans (Nat.le_of_eq left.symm)
        (Nat.div_le_div_right (Nat.le_of_lt (advance D e))))
  rcases (spec q a).2.2 with zero|bad
  · rw [← same,zero] at left
    simp only [block,Nat.pow_zero,Nat.div_one] at left
    exact Nat.ne_of_lt (advance D ux) left
  apply bad
  rw [same]
  exact fun y z m n => (constant y m).trans (constant z n).symm

end Bridge.Clean.Time.Nest
