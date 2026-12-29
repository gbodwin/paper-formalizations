import Directed.Amplify
namespace Directed.Fair
open Adaptive Finset

inductive Code (X : Type) where
  | emit (x : X)
  | fork (q : ℚ) (l r : Code X)

namespace Code
variable {X Y : Type}

def bind (c : Code X) (g : X → Code Y) : Code Y :=
  match c with
  | .emit x => g x
  | .fork q l r => .fork q (bind l g) (bind r g)

def depth : Code X → ℕ
  | .emit _ => 0
  | .fork _ l r => max l.depth r.depth + 1

def ok : Code X → Prop
  | .emit _ => True
  | .fork q l r => 0 ≤ q ∧ q ≤ 1 ∧ l.ok ∧ r.ok

noncomputable def val (c : Code X) (f : X → ℝ) : ℝ :=
  match c with
  | .emit x => f x
  | .fork q l r => q*l.val f + (1-(q:ℝ))*r.val f

def step (c : Code X) (b : Bool) : Code X :=
  match c with
  | .emit x => .emit x
  | .fork q l r =>
    if 2*q ≤ 1 then
      if b then r else .fork (2*q) l r
    else
      if b then .fork (2*q-1) l r else l

/-- Supply a finite prefix. An emitted value is absorbing. -/
def read : List Bool → Code X → Code X
  | [],c => c
  | b::t,c => read t (step c b)

theorem read_append (u v : List Bool) (c : Code X) :
    read (u++v) c = read v (read u c) := by
  induction u generalizing c with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem stable (t : List Bool) (x : X) : read t (emit x) = emit x := by
  induction t with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem bind_ok (c : Code X) (g : X → Code Y) (h : c.ok) (hg : ∀ x, (g x).ok) :
    (c.bind g).ok := by
  induction c with
  | emit x => exact hg x
  | fork q l r il ir =>
    obtain ⟨a,b,u,v⟩ := h
    exact ⟨a,b,il u,ir v⟩

theorem bind_val (c : Code X) (g : X → Code Y) (f : Y → ℝ) :
    (c.bind g).val f = c.val (fun x => (g x).val f) := by
  induction c with
  | emit => rfl
  | fork q l r il ir => simp only [bind,val,il,ir]

theorem bind_depth (c : Code X) (g : X → Code Y) {d : ℕ} (h : ∀ x, (g x).depth ≤ d) :
    (c.bind g).depth ≤ c.depth+d := by
  induction c with
  | emit x => simpa [bind,depth] using h x
  | fork q l r il ir => simp only [bind,depth]; omega

theorem step_ok {c : Code X} (h : c.ok) (b : Bool) : (c.step b).ok := by
  cases c with
  | emit => exact h
  | fork q l r =>
    obtain ⟨a,e,u,v⟩ := h
    cases b <;> simp only [step,Bool.false_eq_true,↓reduceIte] <;> split
    · exact ⟨by linarith,by assumption,u,v⟩
    · exact u
    · exact v
    · exact ⟨by linarith,by linarith,u,v⟩

theorem conserve (c : Code X) (f : X → ℝ) :
    ((c.step false).val f+(c.step true).val f)/2 = c.val f := by
  cases c with
  | emit => simp only [step,val]; ring
  | fork q l r =>
    simp only [step,Bool.false_eq_true,↓reduceIte]
    split <;> simp only [val,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_sub,Rat.cast_one] <;> ring

theorem range_val {c : Code X} (h : c.ok) {f : X → ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    0 ≤ c.val f ∧ c.val f ≤ 1 := by
  induction c with
  | emit x => exact hf x
  | fork q l r il ir =>
    obtain ⟨a,b,u,v⟩ := h
    have qa : 0 ≤ (q:ℝ) := by exact_mod_cast a
    have qb : 0 ≤ 1-(q:ℝ) := sub_nonneg.mpr (by exact_mod_cast b)
    rw [val]
    exact ⟨add_nonneg (mul_nonneg qa (il u).1) (mul_nonneg qb (ir v).1),
      (add_le_add (mul_le_mul_of_nonneg_left (il u).2 qa)
        (mul_le_mul_of_nonneg_left (ir v).2 qb)).trans_eq (by ring)⟩
end Code
end Directed.Fair
