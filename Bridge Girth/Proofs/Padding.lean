import Grid
set_option autoImplicit false
namespace Bridge.Thick
open Example Clean
abbrev Pad := Nat × Nat
def region (j a : Nat) := if a = 0 then 1 else if a = j+1 then 0 else 2
def member (_j m d : Nat) (f : Nat → Nat) (I : Nat → Nat → Prop) (p : Nat) (x : Pad) : Prop :=
  (x.1 = 0 ∧ I p x.2) ∨
  (0 < x.1 ∧ x.1 ≤ m+1 ∧ x.2 < d ∧ f (x.1-1) = p)

def before (j : Nat) (E : Edge Nat Nat) (p : Nat) (x y : Pad) : Prop :=
  region j x.1 < region j y.1 ∨
  (region j x.1 = region j y.1 ∧
    ((x.1 = 0 ∧ y.1 = 0 ∧ E p x.2 y.2) ∨
    (0 < x.1 ∧ 0 < y.1 ∧ (x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2)))))

def padded (j m d : Nat) (f : Nat → Nat) (E : Edge Nat Nat) (I : Nat → Nat → Prop) :
    Edge Nat Pad := fun p x y => member j m d f I p x ∧ member j m d f I p y ∧ before j E p x y

variable {j m d : Nat} {f : Nat → Nat} {E : Edge Nat Nat} {I : Nat → Nat → Prop}

theorem padSystem (h : System E I) : System (padded j m d f E I) (member j m d f I) := by
  constructor
  · intro p x a
    have z := a.2.2
    have e : ¬E p x.2 x.2 := h.irr
    simp [before,e] at z
  · intro p x y z a b
    refine ⟨a.1,b.2.1,?_⟩
    have xy := a.2.2
    have yz := b.2.2
    unfold before at *
    rcases xy with lt|⟨eq,one|two⟩ <;> rcases yz with lt'|⟨eq',one'|two'⟩ <;> try omega
    exact .inr ⟨eq.trans eq',.inl ⟨one.1,one'.2.1,h.trans one.2.2 one'.2.2⟩⟩
  · exact fun a => ⟨a.1,a.2.1⟩
  · intro p x y a b ne
    have diff : x.1 ≠ y.1 ∨ x.2 ≠ y.2 := by
      by_cases q : x.1 = y.1
      · exact .inr (fun e => ne (Prod.ext q e))
      · exact .inl q
    suffices both : before j E p x y ∨ before j E p y x from
      both.imp (fun h => ⟨a,b,h⟩) (fun h => ⟨b,a,h⟩)
    unfold before
    by_cases eq : region j x.1 = region j y.1
    · by_cases core : x.1 = 0
      · have core' : y.1 = 0 := by
          apply Classical.byContradiction; intro nz
          simp [region,core,nz] at eq; split at eq <;> omega
        have left : I p x.2 := (a.resolve_right (fun h => by have := h.1; omega)).2
        have right : I p y.2 := (b.resolve_right (fun h => by have := h.1; omega)).2
        have := h.total left right (by omega)
        exact this.imp (fun e => .inr ⟨eq,.inl ⟨core,core',e⟩⟩) (fun e => .inr ⟨eq.symm,.inl ⟨core',core,e⟩⟩)
      · have yne : y.1 ≠ 0 := by
          intro e; rw [e] at eq; simp [region,core] at eq; split at eq <;> omega
        omega
    · omega

theorem unwrap {p : Nat} {x y : Pad} (a : padded j m d f E I p x y)
    (hx : x.1 = 0) (hy : y.1 = 0) : E p x.2 y.2 := by
  have b := a.2.2
  unfold before at b
  rw [hx,hy] at b
  simpa using b

theorem padFree {A : Nat → Nat → Prop} {k : Nat} (free : Free E A k) :
    Free (padded j m d f E I) A k := by
  intro r n v e le w
  have shared : ∀ p q x, p ≠ q → member j m d f I p x → member j m d f I q x →
      x.1 = 0 := by
    intro p q x ne a b; unfold member at *; omega
  have base : ∀ i, i ≤ n → (v i).1 = 0 := by
    intro i hi
    by_cases first : i = 0
    · subst i
      exact shared _ _ _ (w.diff 0 w.pos) (w.step 0 w.pos).1 w.river.1
    have prev := w.step (i-1) (by omega)
    rw [show i-1+1 = i by omega] at prev
    by_cases last : i = n
    · subst i; exact shared _ _ _ (w.diff _ (by omega)) prev.2.1 w.river.2.1
    · exact shared _ _ _ (w.paths _ _ (by omega) (by omega)) prev.2.1 (w.step i (by omega)).1
  refine free (r := r) (v := fun i => (v i).2) (e := e) le
    ⟨⟨w.pos,unwrap w.river (base _ (by omega)) (base _ (by omega)),
      fun i hi => unwrap (w.step i hi) (base _ (by omega)) (base _ hi),w.prior,w.diff⟩,?_,w.paths⟩
  intro a b lt hb eq
  exact w.nodes a b lt hb (Prod.ext ((base a (by omega)).trans (base b hb).symm) eq)
end Bridge.Thick
