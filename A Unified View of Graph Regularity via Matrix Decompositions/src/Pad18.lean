import GraphRegularity.Core
import GraphRegularity.Optimization

noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Pad
variable {V : Type} [Fintype V] {a b : ℕ}

def Simple (A : Mat V) := (∀ i, A (i,i) = 0) ∧
  (∀ p, A p.swap = A p) ∧ ∀ p, A p = 0 ∨ A p = 1

def field (A : Mat V) (S : V → Bool) := rect A (S,fun i => !S i)
def bal (S : V → Bool) := 2 * (univ.filter fun x => S x).card = Fintype.card V

theorem field_eq (A : Mat V) (S : V → Bool) :
    field A S = Dynamic.score A (univ.filter fun x => S x) := by
  simp [field,Dynamic.score,Dynamic.cutOf,rect,inside]

theorem bounds {A : Mat V} (h : Simple A) (C : Cut V) :
    0 ≤ rect A C ∧ rect A C ≤ total A := by
  constructor
  · apply sum_nonneg
    intro p _
    rcases h.2.2 p with e|e <;> simp [e]; split <;> norm_num
  · apply sum_le_sum
    intro p _
    rcases h.2.2 p with e|e <;> simp [e]; split <;> norm_num

theorem integral {A : Mat V} (h : Simple A) (S : V → Bool) :
    ∃ k : ℕ, field A S = k := by
  refine ⟨∑ p, if inside (S,fun i => !S i) p ∧ A p = 1 then 1 else 0, ?_⟩
  rw [field,rect,Nat.cast_sum]
  apply sum_congr rfl
  intro p _
  rcases h.2.2 p with e|e <;> simp [e]

abbrev Z (V : Type) (a b : ℕ) := V ⊕ (Fin a ⊕ Fin b)
abbrev X (V : Type) (a b : ℕ) := Bool × Z V a b
def inj (a b : ℕ) (i : V) : X V a b := (true,.inl i)
def left (i : Fin a) : X V a b := (true,.inr (.inl i))
def right (i : Fin b) : X V a b := (true,.inr (.inr i))

def L : X V a b → Bool
  | (true,.inr (.inl _)) => true
  | _ => false
def R : X V a b → Bool
  | (true,.inr (.inr _)) => true
  | _ => false

def term (C : Cut V) : Mat V := fun p => if inside C p then 1 else 0
def H : Mat (X V a b) := term (L,R) + term (R,L)
def old (A : Mat V) : Mat (X V a b)
  | ((true,.inl i),(true,.inl j)) => A (i,j)
  | _ => 0
def pad (A : Mat V) (a b : ℕ) : Mat (X V a b) := old A + H

omit [Fintype V] in
theorem simple {A : Mat V} (h : Simple A) (a b : ℕ) : Simple (pad A a b) := by
  have sym (x y : V) : A (y,x) = A (x,y) := h.2.1 (x,y)
  refine ⟨?_,?_,?_⟩
  · rintro ⟨_|_,i|i|i⟩ <;> simp [pad,old,H,L,R,term,inside,h.1]
  · rintro ⟨⟨_|_,i|i|i⟩,⟨_|_,j|j|j⟩⟩ <;> simp [pad,old,H,L,R,term,inside,sym]
  · rintro ⟨⟨_|_,i|i|i⟩,⟨_|_,j|j|j⟩⟩ <;> simp [pad,old,H,L,R,term,inside,h.2.2]

omit [Fintype V] in
theorem simpleH : Simple (H : Mat (X V a b)) := by
  have e : pad (0 : Mat V) a b = H := by
    funext p
    rcases p with ⟨⟨_|_,i|i|i⟩,⟨_|_,j|j|j⟩⟩ <;> simp [pad,old]
  rw [← e]
  exact simple (by simp [Simple]) a b

theorem old_rect (A : Mat V) (C : Cut (X V a b)) :
    rect (old A) C = rect A (C.1 ∘ inj a b,C.2 ∘ inj a b) := by
  simp [rect,Fintype.sum_prod_type,Fintype.sum_sum_type,
    old,inside,inj,ite_and]

theorem total_terms :
    total (term (L,R) : Mat (X V a b)) = a * (b:ℝ) ∧
    total (term (R,L) : Mat (X V a b)) = a * (b:ℝ) := by
  simp only [total,Fintype.sum_prod_type,Fintype.sum_sum_type,Fintype.sum_bool]
  simp [
    L,R,term,inside,mul_comm]

theorem total_all (A : Mat V) (a b : ℕ) :
    total (pad A a b) = total A + 2 * (a:ℝ) * b := by
  have e := old_rect (a := a) (b := b) A (fun _ => true,fun _ => true)
  simp only [rect,inside,Bool.and_self,Function.comp_apply,ite_true] at e
  rw [pad,H,total]
  simp only [Pi.add_apply,sum_add_distrib]
  change total (old A : Mat (X V a b)) + (total (term (L,R) : Mat (X V a b)) + total (term (R,L) : Mat (X V a b))) = _
  change total (old A : Mat (X V a b)) = total A at e
  rw [e, (total_terms (V := V) (a := a) (b := b)).1,
    (total_terms (V := V) (a := a) (b := b)).2]
  unfold total
  ring

def lift (a b : ℕ) (S : V → Bool) : X V a b → Bool := fun x =>
  let z := Sum.elim S (Sum.elim (fun _ => true) (fun _ => false)) x.2
  if x.1 then z else !z

theorem lift_bal (a b : ℕ) (S : V → Bool) : bal (lift a b S) := by
  unfold bal
  rw [Finset.card_eq_sum_ones,sum_filter,Fintype.sum_prod_type,Fintype.sum_bool,← sum_add_distrib]
  have h (z : Z V a b) : (if lift a b S (true,z) then 1 else 0 : ℕ) +
      (if lift a b S (false,z) then 1 else 0) = 1 := by
    simp only [lift,ite_true,Bool.false_eq_true,ite_false]
    split <;> simp_all
  rw [sum_congr rfl (fun i _ => h i)]
  simp [X,Fintype.card_prod]

theorem score_split (A : Mat V) (U : X V a b → Bool) :
    field (pad A a b) U = field A (U ∘ inj a b) +
    ∑ i : Fin a, ∑ j : Fin b,
      if U (left i) ≠ U (right j) then (1:ℝ) else 0 := by
  have e := old_rect A (U,fun i => !U i)
  rw [pad, field, rect]
  simp only [Pi.add_apply,ite_add_zero,sum_add_distrib]
  unfold rect at e
  rw [e]
  apply congrArg (_ + ·)
  simp only [Fintype.sum_prod_type,Fintype.sum_sum_type,Fintype.sum_bool]
  simp [H,term,L,R,inside,left,right,-Finset.sum_boole]
  rw [sum_comm (s := (univ : Finset (Fin b))),← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  have aux (x y : Bool) : ((if x = true ∧ y = false then 1 else 0 : ℝ) + if y = true ∧ x = false then 1 else 0) = if ¬ x = y then 1 else 0 := by cases x <;> cases y <;> simp
  exact aux _ _

theorem lift_score (A : Mat V) (a b : ℕ) (S : V → Bool) :
    field (pad A a b) (lift a b S) = field A S + a * (b:ℝ) := by
  rw [score_split]
  simp [Function.comp_def,inj,left,right,lift]

theorem upper (A : Mat V) (U : X V a b → Bool) :
    field (pad A a b) U ≤ field A (U ∘ inj a b) + a * (b:ℝ) := by
  rw [score_split]
  apply add_le_add_right
  apply le_trans (b := ∑ _ : Fin a, ∑ _ : Fin b, (1:ℝ))
  · apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    split <;> norm_num
  · simp

def near (A : Mat V) (bisect : Bool) (ε : ℝ) (S : V → Bool) :=
  (bisect = true → bal S) ∧
  ∀ T, (bisect = true → bal T) → field A T ≤ field A S + ε

theorem restrict {A : Mat V} {U : X V a b → Bool} {bisect : Bool} {δ : ℝ}
    (h : near (pad A a b) bisect δ U) : near A false δ (U ∘ inj a b) := by
  refine ⟨by simp,fun S _ => ?_⟩
  have e := h.2 (lift a b S) fun _ => lift_bal a b S
  rw [lift_score] at e
  linarith only [e, upper A U]

end GraphRegularity.Pad
