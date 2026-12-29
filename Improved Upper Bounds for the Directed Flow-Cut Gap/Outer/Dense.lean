import Outer.Ports
namespace Directed.Outer
open Weighted Finset
variable {I J Z : Type} [DecidableEq I] [DecidableEq J] [DecidableEq Z]
  [Fintype I] [Fintype J] [Fintype Z]

abbrev Dense (I J Z : Type) := Index I J Z → (Column I J Z → ℤ) × ℤ

def coordinate (t : Term I J Z) : Option (Column I J Z) :=
  match t with
  | .weight i => some (.inl i)
  | .label j x => some (.inr (j,x))
  | _ => none
def entry (t : Term I J Z) (x : Column I J Z) : ℤ :=
  if coordinate t = some x then 1 else 0
def constant : Term I J Z → ℤ
  | .one => 1
  | _ => 0
def dense (M : Index I J Z → Row I J Z) : Dense I J Z := fun i =>
  let (a,b,c) := M i
  (fun x => entry a x - entry b x - entry c x,constant b + constant c - constant a)
def cost (c : I → ℚ) : Column I J Z → ℚ := Sum.elim c (fun _ => 0)
def vec (w : I → ℚ) (d : J → Z → ℚ) : Column I J Z → ℚ :=
  Sum.elim w (fun x => d x.1 x.2)
def satisfies (A : Dense I J Z) (x : Column I J Z → ℚ) :=
  ∀ i, ∑ k, ((A i).1 k:ℚ) * x k ≤ ((A i).2:ℚ)

omit [Fintype I] [Fintype J] [Fintype Z] in
theorem small (M : Index I J Z → Row I J Z) (i : Index I J Z) :
    (∀ k, -2 ≤ (dense M i).1 k ∧ (dense M i).1 k ≤ 1) ∧
    -1 ≤ (dense M i).2 ∧ (dense M i).2 ≤ 2 := by
  have t (a : Term I J Z) : 0 ≤ constant a ∧ constant a ≤ 1 := by cases a <;> norm_num [constant]
  obtain ⟨a,b,c,e⟩ : ∃ a b c, M i = (a,b,c) := ⟨_,_,_,rfl⟩
  simp only [dense,e]
  constructor
  · intro k
    unfold entry
    split_ifs <;> decide
  have := t a
  have := t b
  have := t c
  omega

theorem term_eval (t : Term I J Z) (w : I → ℚ) (d : J → Z → ℚ) :
    (∑ k, (entry t k:ℚ)*vec w d k) + (constant t:ℚ) = t.get w d := by
  cases t <;> simp [entry,constant,coordinate,Term.get,vec,ite_mul]

omit [DecidableEq I] [DecidableEq J] [DecidableEq Z] in
theorem objective (c w : I → ℚ) (d : J → Z → ℚ) :
    (∑ k, cost c k * vec w d k) = bill c w := by
  rw [Fintype.sum_sum_type]
  simp [cost,vec,bill]

theorem exact_rows (M : Index I J Z → Row I J Z) (w : I → ℚ) (d : J → Z → ℚ) :
    satisfies (dense M) (vec w d) ↔ Holds M w d := by
  apply forall_congr'
  intro i
  obtain ⟨a,b,c,e⟩ : ∃ a b c, M i = (a,b,c) := ⟨_,_,_,rfl⟩
  simp only [dense,e, Int.cast_sub,Int.cast_add,sub_mul,sum_sub_distrib]
  rw [←term_eval a,←term_eval b,←term_eval c]
  constructor <;> intro h <;> linarith

def objectiveSize (c : I → ℚ) :=
  univ.sup (fun i => (c i).num.natAbs.log2 + (c i).den.log2 + 2)

def encodeSize (r m b : ℕ) := (r+1)+(m+1)+(b+1)+3*r*(m+1)+m*(2*b+4)
def dimensionsFee (r m h : ℕ) :=
  layer m 20 + layer r (32+sweep h 10 + sweep m 24) + indexFee h

def rowsMax (h : ℕ) := 2*h+h*h*(1+2*h+h*h)
def colsMax (h : ℕ) := h+h*h*h
def input (h b : ℕ) := encodeSize (rowsMax h) (colsMax h) b
def prepareFee (h : ℕ) := dimensionsFee (rowsMax h) (colsMax h) h

omit [DecidableEq I] [DecidableEq J] [DecidableEq Z] in
theorem dims {h : ℕ} (a : Fintype.card I ≤ h) (b : Fintype.card J ≤ h*h)
    (z : Fintype.card Z ≤ h) (B : ℕ) :
    let r := Fintype.card (Index I J Z)
    let m := Fintype.card (Column I J Z)
    encodeSize r m B ≤ input h B ∧ dimensionsFee r m h ≤ prepareFee h := by
  intro r m
  obtain ⟨i,j⟩ := dimensions I J Z
  have rm : r ≤ rowsMax h := j.le.trans (by unfold rowsMax; gcongr)
  have mm : m ≤ colsMax h := i.le.trans (by unfold colsMax; gcongr)
  constructor
  · unfold input encodeSize; gcongr
  · unfold prepareFee dimensionsFee layer indexFee sweep; gcongr
end Directed.Outer
