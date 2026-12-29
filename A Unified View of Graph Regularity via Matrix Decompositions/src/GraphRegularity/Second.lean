import GraphRegularity.First
noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace GraphRegularity.Clique
variable {V : Type} [Fintype V]

def double (X : Mat V) : Mat (Bool × V) := fun p =>
  if p.1.1 then (if p.2.1 then X (p.1.2,p.2.2) else 0)
  else (if p.2.1 then 0 else -X (p.1.2,p.2.2))

def restrictSide (a : Bool × V → Bool) (b : Bool) := side (fun i => a (b,i))
def left (C : Cut (Bool × V)) := restrictSide C.1
def right (C : Cut (Bool × V)) := restrictSide C.2

theorem card_split (a : Bool × V → Bool) :
    (side a).card = (restrictSide a true).card + (restrictSide a false).card := by
  simp only [side,restrictSide,card_filter,Fintype.sum_prod_type,Fintype.sum_bool]

theorem double_rect (X : Mat V) (C : Cut (Bool × V)) :
    rect (double X) C = sub X (left C true) (right C true) -
      sub X (left C false) (right C false) := by
  let cut (b : Bool) : Cut V := (fun i => C.1 (b,i), fun i => C.2 (b,i))
  change _ = sub X (side (cut true).1) (side (cut true).2) -
    sub X (side (cut false).1) (side (cut false).2)
  rw [← rect_eq_sub,← rect_eq_sub]
  simp [rect,Fintype.sum_prod_type,double,inside,cut,
    sub_eq_add_neg,← sum_neg_distrib,neg_ite]

theorem double_zero (X : Mat V) : total (double X) = 0 := by
  have h := double_rect X (whole _)
  simpa [rect,whole,inside,left,right,restrictSide,total] using h

theorem root_cs {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Real.sqrt (a*c) + Real.sqrt (b*d) ≤ Real.sqrt ((a+b)*(c+d)) := by
  apply Real.le_sqrt_of_sq_le
  rw [Real.sqrt_mul ha,Real.sqrt_mul hb]
  have hh := sq_nonneg (Real.sqrt a * Real.sqrt d - Real.sqrt b * Real.sqrt c)
  rw [sub_sq,mul_pow,mul_pow,Real.sq_sqrt ha,Real.sq_sqrt hb,Real.sq_sqrt hc,
    Real.sq_sqrt hd] at hh
  rw [add_sq,mul_pow,mul_pow,Real.sq_sqrt ha,Real.sq_sqrt hb,Real.sq_sqrt hc,Real.sq_sqrt hd]
  linarith

omit [Fintype V] in
theorem restore_val (X : Mat V) (S T : Finset V) :
    |sub X S T| = val X S T * Real.sqrt ((S.card:ℝ)*T.card) := by
  rcases S.eq_empty_or_nonempty with rfl|hs
  · simp [sub]
  rcases T.eq_empty_or_nonempty with rfl|ht
  · simp [sub]
  have hp := card_pos.mpr hs
  have hq := card_pos.mpr ht
  rw [val,div_mul_cancel₀ _ (by positivity)]

def extract (X : Mat V) (C : Cut (Bool × V)) :=
  let f (b : Bool) := val X (left C b) (right C b)
  if f false ≤ f true then true else false

theorem double_le (X : Mat V) (C : Cut (Bool × V)) :
    score (input (double X) (ones _)) (atom (ones _) C) ≤
      val X (left C (extract X C)) (right C (extract X C)) := by
  let f (b : Bool) := val X (left C b) (right C b)
  let m := f (extract X C)
  have hm : 0 ≤ m := by unfold m f val; positivity
  have ht (b : Bool) : f b ≤ m := by
    change f b ≤ f (if f false ≤ f true then true else false)
    cases b <;> split <;> first | exact le_rfl | assumption | exact le_of_not_ge ‹_›
  rw [score,inner_atom,double_rect,norm_atom,card_split,card_split,Nat.cast_add,Nat.cast_add]
  by_cases h : ((left C true).card:ℝ)+(left C false).card = 0 ∨
      ((right C true).card:ℝ)+(right C false).card = 0
  · change _ / Real.sqrt ((((left C true).card:ℝ)+(left C false).card)*
      (((right C true).card:ℝ)+(right C false).card)) ≤ m
    rcases h with h|h <;> simp [h,hm]
  apply (div_le_iff₀ (Real.sqrt_pos.mpr (mul_pos
    (lt_of_le_of_ne (by positivity) (Ne.symm (not_or.mp h).1))
    (lt_of_le_of_ne (by positivity) (Ne.symm (not_or.mp h).2))))).mpr
  apply (abs_sub _ _).trans
  rw [restore_val,restore_val]
  apply (add_le_add (mul_le_mul_of_nonneg_right (ht true) (Real.sqrt_nonneg _))
    (mul_le_mul_of_nonneg_right (ht false) (Real.sqrt_nonneg _))).trans
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (root_cs (by positivity) (by positivity)
    (by positivity) (by positivity)) hm


def liftSide (S : Finset V) (x : Bool × V) := x.1 && decide (x.2 ∈ S)

theorem lifted (X : Mat V) (S T : Finset V) :
    score (input (double X) (ones _)) (atom (ones _) (liftSide S,liftSide T)) = val X S T := by
  rw [score,inner_atom,double_rect,norm_atom,card_split,card_split]
  simp [left,right,restrictSide,side,liftSide,val,sub]

theorem hard_bound (e : Rel V) (p) : |hard e p| ≤ boost V := by
  have hp : 1 ≤ penalty V := pen
  have hh : penalty V ≤ boost V := by unfold boost cost; nlinarith
  by_cases h : p.1 = p.2
  · simp [hard,off,h,abs_of_pos boost_pos]
  · simpa [hard,h] using (off_le e p).trans hh

theorem double_bound (e : Rel V) (p) : |double (hard e) p| ≤ boost V := by
  unfold double
  split_ifs <;> simp [hard_bound,boost_pos.le]

theorem hard_symm (e : Rel V) (hs : ∀ i j, e i j = e j i) (p) :
    hard e p.swap = hard e p := by
  have hh := hs p.2 p.1
  simp only [hard,off,Prod.fst_swap,Prod.snd_swap,hh,eq_comm]

def instanceMat (e : Rel V) := shifted (double (hard e)) (boost V)

theorem instance_pos (e : Rel V) (p) : 0 < instanceMat e p := by
  unfold instanceMat shifted
  linarith [(abs_le.mp (double_bound e p)).1,boost_pos (V:=V)]

theorem instance_symm (e : Rel V) (hs : ∀ i j, e i j = e j i) (p) :
    instanceMat e p.swap = instanceMat e p := by
  obtain ⟨⟨a,i⟩,⟨b,j⟩⟩ := p
  have he : hard e (j,i) = hard e (i,j) := hard_symm e hs (i,j)
  cases a <;> cases b <;> simp [instanceMat,shifted,double,he]

theorem solve_double (e : Rel V) (v : V) (C : Cut (Bool × V))
    (hc : ∀ D, score (input (double (hard e)) (ones _)) (atom (ones _) D) ≤
      score (input (double (hard e)) (ones _)) (atom (ones _) C)) :
    let b := extract (hard e) C
    left C b = right C b ∧ complete e (left C b) ∧
      ∀ U, complete e U → U.card ≤ (left C b).card := by
  intro b
  apply reduction e v
  intro U W
  rw [← lifted]
  exact (hc _).trans (double_le (hard e) C)

def Maximizes (X : Vec (V × V)) (C : Cut V) : Prop :=
    ∀ D, score X (atom (ones _) D) ≤ score X (atom (ones _) C)

def residualAt (A : Mat V) (i : ℕ) :=
  input A (ones V) - approx (input A (ones V)) (atom (ones V)) i

theorem picked (A : Mat V) (i : ℕ) :
    Maximizes (residualAt A i) (pick (input A (ones V)) (atom (ones V)) i) :=
  fun C => chosen_max A i C

theorem first_eq (e : Rel V) :
    residualAt (instanceMat e) 1 = input (double (hard e)) (ones _) :=
  first_residual (double (hard e)) (boost_pos (V:=V)) (double_bound e) (double_zero (hard e))

theorem second_step (e : Rel V) (v : V) (C : Cut (Bool × V))
    (h : Maximizes (residualAt (instanceMat e) 1) C) :
    let b := extract (hard e) C
    left C b = right C b ∧ complete e (left C b) ∧
      ∀ U, complete e U → U.card ≤ (left C b).card := by
  rw [first_eq] at h
  exact solve_double e v C h

end GraphRegularity.Clique
