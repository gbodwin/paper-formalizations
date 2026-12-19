import OnlineReachabilityPreservers.WindowStripTransfer

/-! Integrating integer charges on a strip. For every pair of adjacent
levels there must be one potential which realizes both increments.
The lifted action then records exact circulation on every short loop. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.WindowStrip
variable {n limit d : ℕ}

abbrev Label (n limit d : ℕ) := Group n limit d
abbrev Point (n limit d : ℕ) := Label n limit d × ℤ

def Varies (f g : Label n limit d → ℤ) (i : Fin n) :=
  ∀ a x, f (shift limit i a * x) - f x = g (shift limit i a * x) - g x

structure Field (n limit d : ℕ) where
  val : Fin n → Label n limit d → ℤ
  compatible : ∀ i j, ¬ Apart i j → ∃ f, Varies (val i) f i ∧ Varies (val j) f j

namespace Field
variable (p : Field n limit d)

def lift (i : Fin n) (a : ZMod d) : Function.End (Point n limit d) :=
  fun v => (shift limit i a * v.1,v.2 + (p.val i (shift limit i a * v.1) - p.val i v.1))

theorem lift_zero (i : Fin n) : p.lift i 0 = 1 := by
  funext v
  change p.lift i 0 v = v
  simp [lift]

theorem lift_add (i : Fin n) (a b : ZMod d) :
    p.lift i (a+b) = p.lift i a * p.lift i b := by
  funext v
  change p.lift i (a+b) v = p.lift i a (p.lift i b v)
  simp only [lift,shift_add,mul_assoc,Prod.mk.injEq,true_and]
  omega

theorem lift_swap (i j : Fin n) (close : ¬ Apart i j) (a b : ZMod d) :
    p.lift i a * p.lift j b = p.lift j b * p.lift i a := by
  obtain ⟨f,left,right⟩ := p.compatible i j close
  funext v
  change p.lift i a (p.lift j b v) = p.lift j b (p.lift i a v)
  unfold Varies at left right
  simp only [lift,left,right]
  simp only [← mul_assoc,commute close a b,Prod.mk.injEq,true_and]
  omega

def model : Model n d (Function.End (Point n limit d)) :=
  ⟨p.lift,p.lift_zero,p.lift_add,p.lift_swap⟩

/-- A path paying z units using at most k generator moves. -/
def Pay (k : ℕ) (x y : Label n limit d) (z : ℤ) :=
  ∃ w : Word n d, w.length ≤ k ∧ ∀ t : ℤ, p.model.eval w (x,t) = (y,t+z)

theorem first (w : Word n d) (x : Point n limit d) :
    (p.model.eval w x).1 = read limit w * x.1 := by
  induction w with
  | nil => simp; rfl
  | cons u l ih =>
    rw [Model.cons,read_cons,mul_assoc,← ih]
    rfl

variable {p} {k m : ℕ} {x y z : Label n limit d} {a b : ℤ}

theorem Pay.trivial (p : Field n limit d) (x : Label n limit d) : p.Pay 0 x x 0 :=
  ⟨[],le_rfl,by intro t; rw [add_zero];rfl⟩

theorem Pay.weaken (h : p.Pay k x y a) (le : k ≤ m) : p.Pay m x y a := by
  obtain ⟨w,l,e⟩ := h
  exact ⟨w,l.trans le,e⟩

theorem Pay.step {i : Fin n} {f : Label n limit d → ℤ}
    (diff : Varies (p.val i) f i) (c : ZMod d) (x : Label n limit d) :
    p.Pay 1 x (shift limit i c * x) (f (shift limit i c * x) - f x) := by
  refine ⟨[(i,c)],le_rfl,fun t => ?_⟩
  change p.lift i c (x,t) = _
  unfold Varies at diff
  simp only [lift,diff]

theorem Pay.trans (h : p.Pay k x y a) (e : p.Pay m y z b) : p.Pay (k+m) x z (a+b) := by
  obtain ⟨u,l,f⟩ := h
  obtain ⟨v,r,g⟩ := e
  refine ⟨v++u,by rw [List.length_append];omega,fun t => ?_⟩
  have eq : p.model.eval (v++u) = p.model.eval v * p.model.eval u := by
    simp [Model.eval]
  rw [eq]
  change p.model.eval v (p.model.eval u (x,t)) = _
  rw [f,g,add_assoc]

theorem Pay.zero [Nontrivial (ZMod d)] (h : p.Pay k x x a) (short : k ≤ limit) : a = 0 := by
  obtain ⟨w,l,f⟩ := h
  have back := p.first w (x,0)
  rw [f] at back
  have one : read limit w = 1 :=
    mul_right_cancel (show read limit w * x = 1 * x by rw [one_mul];exact back.symm)
  have e := f 0
  rw [p.model.transfer w (l.trans short) one] at e
  change (x,(0:ℤ)) = (x,0+a) at e
  simpa using (congrArg Prod.snd e.symm)

end Field
end OnlineReachabilityPreservers.WindowStrip
