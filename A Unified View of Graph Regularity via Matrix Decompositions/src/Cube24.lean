import Mass21
noncomputable section
open scoped Classical
open Finset Greedy
namespace Walsh
variable {I V : Type} [Fintype I] [Fintype V]

structure Cube (I : Type) [Fintype I] where
  W : System I
  z : I
  zero : ∀ x, W.f z x = 1
  sym : ∀ i j, W.f i j = W.f j i
  add : I → I → I
  comm : ∀ x y, add x y = add y x
  mul : ∀ i x y, W.f i (add x y) = W.f i x * W.f i y

def base : Cube Bool where
  W := two
  z := false
  zero := by simp [two]
  sym := by simp [two,and_comm]
  add := Bool.xor
  comm := by intro x y;cases x <;> cases y <;> rfl
  mul := by intro i x y;cases i <;> cases x <;> cases y <;> norm_num [two]

def times (C : Cube I) (D : Cube V) : Cube (I × V) where
  W := prodSys C.W D.W
  z := (C.z,D.z)
  zero := by simp [prodSys,kr,C.zero,D.zero]
  sym := by intro i j;unfold prodSys;simp only [kr];rw [C.sym,D.sym]
  add := fun x y => (C.add x.1 y.1,D.add x.2 y.2)
  comm := by intro x y;rw [C.comm,D.comm]
  mul := by simp only [prodSys,kr,C.mul,D.mul]; intros;ring

theorem cubes (d : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I), Fintype.card I = 2^(d+1) ∧ Nonempty (Cube I) := by
  induction d with
  | zero => exact ⟨Bool,inferInstance,inferInstance,by simp,⟨base⟩⟩
  | succ n ih =>
    obtain ⟨I,inst,ne,h,⟨C⟩⟩ := ih
    exact ⟨I × Bool,inferInstance,inferInstance,by rw [Fintype.card_prod,h,Fintype.card_bool,pow_succ _ (n+1)],⟨times C base⟩⟩

theorem delta (C : Cube I) (i x y : I) :
    ∑ j, C.W.f j i * C.W.f j x * C.W.f j y =
      if i = C.add x y then (Fintype.card I:ℝ) else 0 := by
  rw [← C.W.orth]
  apply sum_congr rfl
  intro j _
  rw [C.sym i j,C.sym (C.add x y) j,C.mul,mul_assoc]

def toggle (p : I → Prop) : (I → Bool) ≃ (I → Bool) :=
  let f := fun (x : I → Bool) i => if p i then !(x i) else x i
  have h : Function.Involutive f := by intro x;funext i;by_cases g : p i <;> simp [f,g]
  ⟨f,f,h,h⟩

theorem negsgn (b : Bool) : sgn (!b) = -sgn b := by cases b <;> simp [sgn]

def bits (I : Type) [Fintype I] : Family I (I → Bool) where
  u := fun i x => sgn (x i)
  sign := fun _ _ => sign_sgn _
  flip := toggle (fun _ => True)
  odd := by simp [toggle,negsgn]
  orth := by
    intro i j
    by_cases h : i=j
    · subst j;simp only [dot,(sign_sgn _).sq,Ec,ite_true]
    have e := Equiv.sum_comp (toggle (fun k => k=i)) (fun x => sgn (x i)*sgn (x j))
    simp only [toggle,Equiv.coe_fn_mk,ite_true,ite_eq_right (Ne.symm h),negsgn,neg_mul,sum_neg_distrib] at e
    rw [dot,E,ite_eq_right h,show ∑ x : I → Bool, sgn (x i)*sgn (x j) = 0 by linarith only [e],zero_div]

abbrev Lab (I : Type) := (I × I) × Bool
abbrev Pt (I : Type) := (I → Bool) × Lab I
abbrev Idx (I : Type) := I × Lab I
variable (C : Cube I)
def table := prodSys (prodSys C.W C.W) two

def U : Family (Idx I) (Pt I) where
  u := fun i x => sgn (x.1 i.1) * (table C).f i.2 x.2
  sign := fun _ _ => (sign_sgn _).mul ((table C).bit _ _)
  flip := Equiv.prodCongr (bits I).flip (Equiv.refl _)
  odd := by simp [bits,toggle,negsgn]
  orth := by
    intro i j
    have a := (bits I).orth i.1 j.1
    have hn : (Fintype.card (I → Bool):ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
    have hl : (Fintype.card (Lab I):ℝ) ≠ 0 := by
      have : Nonempty I := ⟨C.z⟩
      exact_mod_cast Fintype.card_pos.ne'
    rw [dot,E,div_eq_iff hn] at a
    have e (x : Pt I) : sgn (x.1 i.1) * (table C).f i.2 x.2 *
        (sgn (x.1 j.1) * (table C).f j.2 x.2) =
        (bits I).u i.1 x.1 * (bits I).u j.1 x.1 * ((table C).f i.2 x.2 * (table C).f j.2 x.2) := by
      simp only [bits]; ring
    rw [dot,E]
    simp_rw [e]
    rw [product_sum (fun x => (bits I).u i.1 x * (bits I).u j.1 x)
      (fun y => (table C).f i.2 y * (table C).f j.2 y),a,(table C).orth,show Fintype.card (Pt I) = Fintype.card (I → Bool) * Fintype.card (Lab I) from Fintype.card_prod _ _,Nat.cast_mul,
      div_eq_iff (mul_ne_zero hn hl)]
    obtain ⟨i,t⟩ := i; obtain ⟨j,b⟩ := j
    by_cases h : i=j <;> by_cases g : t=b <;> simp [h,g]

def orient {T : Type} (F : Family T V) (r : T → ℝ) (h : ∀ i, Sign (r i)) : Family T V where
  u := fun i x => r i * F.u i x
  sign := fun i x => (h i).mul (F.sign i x)
  flip := F.flip
  odd := by simp [F.odd]
  orth := by
    intro i j
    have e (x) : r i * F.u i x * (r j * F.u j x) = r i*r j * (F.u i x * F.u j x) := by ring
    unfold dot
    simp_rw [e,Em]
    change r i*r j * dot (F.u i) (F.u j) = _
    rw [F.orth]
    split
    next a => subst j; rw [(h i).sq,one_mul]
    next => ring
end Walsh
