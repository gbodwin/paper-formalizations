import Restoration.Work
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Restoration.Work
open Finset
noncomputable section

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E] [Fintype V]
  {G : Graph V E} {F : Finset E} {B : Matching} (C : Cited E B)

/-- Initialize one register per vertex, scan the edges, read the answer. -/
def ask (G : Graph V E) (F : Finset E) (x y : V) : Option ℝ × ℕ :=
  let z := Relax.run G F univ.toList y (Fintype.card E)
  (z.1 x,Fintype.card V + z.2 + 1)

def distTime (n m : ℕ) := n + m*m + 1

theorem ask_spec (G : Graph V E) (F : Finset E) (x y : V) :
    (ask G F x y).1 = (Relax.table G F).query x y ∧
    (ask G F x y).2 = distTime (Fintype.card V) (Fintype.card E) := by
  obtain ⟨eq,len⟩ := Relax.query_work G F x y
  exact ⟨eq,by simp only [ask,len,distTime]⟩

def same (G : Graph V E) (F : Finset E) (x y u v : V) (w d : ℝ) : Prop × ℕ :=
  let p := ask G F x u
  let q := ask G ∅ v y
  ((match p.1, q.1 with
    | some a, some c => a + w + c < d
    | _, _ => False), p.2 + q.2)

def diff (G : Graph V E) (F : Finset E) (x y u v z t : V) (w h d : ℝ) : Prop × ℕ :=
  let p := ask G F x u
  let q := ask G ∅ v z
  let r := ask G ∅ t y
  ((match p.1, q.1, r.1 with
    | some a, some c, some b => a + w + (c + h + b) < d
    | _, _, _ => False), p.2 + q.2 + r.2)

/-- Evaluate the two or four constant-size expressions without early exit. -/
def entry (G : Graph V E) (F : Finset E) (x y : V) (d : ℝ) (e b : E) : Prop × ℕ :=
  if b = e then
    let a := same G F x y (G.src b) (G.dst b) (G.w b) d
    let c := same G F x y (G.dst b) (G.src b) (G.w b) d
    (a.1 ∨ c.1, a.2+c.2)
  else
    let f := fun u v z t => diff G F x y u v z t (G.w b) (G.w e) d
    let a := f (G.src b) (G.dst b) (G.src e) (G.dst e)
    let c := f (G.src b) (G.dst b) (G.dst e) (G.src e)
    let g := f (G.dst b) (G.src b) (G.src e) (G.dst e)
    let h := f (G.dst b) (G.src b) (G.dst e) (G.src e)
    (a.1 ∨ c.1 ∨ g.1 ∨ h.1, a.2+c.2+g.2+h.2)

theorem entry_spec (G : Graph V E) (F : Finset E) (x y : V) (d : ℝ) (e b : E) :
    (entry G F x y d e b).1 = baseTest (Relax.table G F) (Relax.table G ∅) x y d e b ∧
    (entry G F x y d e b).2 =
      entryQueries e b * distTime (Fintype.card V) (Fintype.card E) := by
  unfold entry baseTest entryQueries
  split
  · refine ⟨rfl,?_⟩
    simp only [same,(ask_spec _ _ _ _).2]
    omega
  · refine ⟨rfl,?_⟩
    simp only [diff,(ask_spec _ _ _ _).2]
    omega

theorem test25 {e b : E} (hb : b ∈ F) (he : e ∈ F) (x y : V) (d : ℝ) :
    (Base G F x y d e b ↔ (entry G F x y d e b).1) ∧
    (entry G F x y d e b).2 ≤ 12 * distTime (Fintype.card V) (Fintype.card E) := by
  obtain ⟨eq,work⟩ := entry_spec G F x y d e b
  rw [eq,work]
  exact ⟨lemma25 _ _ hb he,Nat.mul_le_mul_right _ (by unfold entryQueries; split <;> decide)⟩

open scoped Classical

def row (G : Graph V E) (F : Finset E) (x y : V) (d : ℝ) (e : E) :=
  F.filter fun b => (entry G F x y d e b).1

theorem row_eq (G : Graph V E) (F : Finset E) (x y : V) (d : ℝ) :
    row G F x y d = testRow (Relax.table G F) (Relax.table G ∅) x y d := by
  funext e
  ext b
  simp only [row,testRow,mem_filter,(entry_spec _ _ _ _ _ _ _).1]

def tables (G : Graph V E) (F : Finset E) (x y : V) (d : ℝ) :=
  ∑ e ∈ F, ∑ b ∈ F, ((entry G F x y d e b).2 + (entry G F y x d e b).2)

theorem tables_eq (G : Graph V E) (F : Finset E) (x y : V) (d : ℝ) :
    tables G F x y d = tableQueries F * distTime (Fintype.card V) (Fintype.card E) := by
  simp only [tables,(entry_spec _ _ _ _ _ _ _).2,tableQueries,two_mul,
    Nat.add_mul,Finset.sum_add_distrib,Finset.sum_mul]

/-- Per query, initialize D and count its final bits. Include constant
control and recording work, and a bounded-arity combination per entry. -/
def price (B : Matching) (n m f : ℕ) : Prices where
  setup := 2*f+1
  distance := distTime n m
  entry := 1
  matching := B.budget f
  update := f*(f+1)

def reduce (C : Cited E B) (G : Graph V E) (F : Finset E) (x y : V) (d : ℝ) :=
  let z := loop C F (row G F x y d) (row G F y x d) F (F.card+1)
  (z.1, 2*F.card+1 + tables G F x y d + 2*(F.card*F.card) + z.2)

theorem reduce_spec (G : Graph V E) (F : Finset E) (x y : V) (d : ℝ) :
    let z := reduce C G F x y d
    let old := faultReduce (active C.solver) (Relax.table G F) (Relax.table G ∅) x y d
    z.1 = old.1 ∧ z.2 ≤ charged (price B (Fintype.card V) (Fintype.card E) F.card) F old.2 := by
  obtain ⟨eq,le⟩ := loop_spec C (row G F x y d) (row G F y x d)
    (fun _ => filter_subset _ _) (fun _ => filter_subset _ _) Subset.rfl (F.card+1)
  simp only [reduce,faultReduce,charged,price,Nat.mul_one,tables_eq,row_eq] at *
  exact ⟨eq,Nat.add_le_add le_rfl le⟩

theorem reduction24 {x y : V} {d : ℝ} (h : Bound G F x y d) :
    let z := reduce C G F x y d
    z.1 ⊆ F ∧ Bound G z.1 x y d ∧ Saturates z.1 (neighbors G F x y d) ∧
      Saturates z.1 (neighbors G F y x d) ∧
      z.2 ≤ envelope (price B (Fintype.card V) (Fintype.card E) F.card) F.card := by
  obtain ⟨eq,le⟩ := reduce_spec C G F x y d
  obtain ⟨sub,v,l,r,_,cnt⟩ := lemma24 (active C.solver) (Relax.table G F) (Relax.table G ∅) h
  dsimp only
  rw [eq]
  exact ⟨sub,v,l,r,le.trans (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ (query_bound F))) le_rfl)
    (Nat.mul_le_mul_right _ cnt))⟩

end
end Restoration.Work

