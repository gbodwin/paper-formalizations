import Original46
import Modular21
set_option autoImplicit false
open Hierarchy Hierarchy.Hop Hierarchy.Hop.Weighted
open scoped Classical
noncomputable section
namespace Ports
variable {I P W : Type} {N K t : ℕ}

/-- The skeleton of the next product, with the fixed permutation
already applied to the labels. Only the one-step facts occur here. -/
structure Layout (I P : Type) (N : ℕ) where
  row : I → ℕ
  bound : ∀ i, row i ≤ N
  arc : I → I → P → Prop
  next : ∀ i j a, arc i j a → row j = row i+1
  simple : ∀ i j a b, arc i j a → arc i j b → a=b
  out : ∀ i j k a, arc i j a → arc i k a → j=k
  inc : ∀ i j k a, arc j i a → arc k i a → j=k

structure Box (W P : Type) (K : ℕ) where
  graph : Weighted W
  cells : graph.Cells K
  D : ℕ
  bound : ∀ w, graph.level w ≤ D
  port : Bool → P → W
  ends : ∀ b a, graph.level (port b a) = if b then D else 0
  separate : ∀ b c a e, port b a = port c e → b=c ∧ a=e
  single : ∀ b a d, d+1=K → ∀ z, cells.tag d (port b a) = cells.tag d z → port b a=z

namespace Layout
variable (L : Layout I P N) (B : Box W P K) [Inhabited W]
def inner (i : I) := 0 < L.row i ∧ L.row i < N
def Vert (L : Layout I P N) (W : Type) [Inhabited W] :=
  {v : I × W // ¬ L.inner v.1 → v.2 = default}

instance [Fintype I] [Fintype W] : Fintype (L.Vert W) := by unfold Vert;infer_instance

def put (i : I) (w : W) : L.Vert W :=
  ⟨(i,if L.inner i then w else default),fun h => ite_eq_right h⟩

abbrev idx (v : L.Vert W) := v.val.1
abbrev loc (v : L.Vert W) := v.val.2

theorem back (v : L.Vert W) : L.put (L.idx v) (L.loc v) = v := by
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · rfl
  by_cases h : L.inner (L.idx v)
  · exact ite_eq_left h
  exact (ite_eq_right h).trans (v.property h).symm

theorem outside {x z : L.Vert W} (e : L.idx x = L.idx z)
    (h : ¬L.inner (L.idx x)) : x=z := by
  have g := x.property h
  have f := z.property (by change ¬L.inner (L.idx z);rwa [← e])
  exact Subtype.ext (Prod.ext e (g.trans f.symm))

theorem put_in {i : I} (h : L.inner i) (w : W) : L.loc (L.put i w) = w :=
  ite_eq_left h

def offset (t : ℕ) (i : I) := L.row i*t+(L.row i-1)*B.D

def level (t : ℕ) (u : L.Vert W) :=
  L.offset B t (L.idx u) + if L.inner (L.idx u) then
    if side (L.row (L.idx u)) then B.graph.level (L.loc u)
    else B.D-B.graph.level (L.loc u)
  else 0

def exit (i : I) (a : P) := L.put i (B.port (side (L.row i)) a)
def enter (i : I) (a : P) := L.put i (B.port (!side (L.row i)) a)

inductive Edge (L : Layout I P N) (B : Box W P K) : L.Vert W → L.Vert W → Prop
  | normal {i : I} {w z : W} : L.inner i → side (L.row i) = true → B.graph.edge w z →
    Edge L B (L.put i w) (L.put i z)
  | reversed {i : I} {w z : W} : L.inner i → side (L.row i) = false → B.graph.edge z w →
    Edge L B (L.put i w) (L.put i z)
  | seam {i j : I} {a : P} : L.arc i j a → Edge L B (L.exit B i a) (L.enter B j a)

theorem atEntry (t : ℕ) (i : I) (a : P) :
    L.level B t (L.enter B i a) = L.offset B t i := by
  unfold level enter
  change L.offset B t i + (if L.inner i then if side (L.row i) then _
    else _ else 0) = _
  by_cases h : L.inner i
  · simp only [ite_eq_left h, L.put_in h,B.ends]
    cases side (L.row i) <;> simp
  simp [h]

theorem atExit (t : ℕ) (i : I) (a : P) :
    L.level B t (L.exit B i a) = L.offset B t i + if L.inner i then B.D else 0 := by
  unfold level exit
  change L.offset B t i + (if L.inner i then if side (L.row i) then _
    else _ else 0) = _
  by_cases h : L.inner i
  · simp only [ite_eq_left h,L.put_in h,B.ends]
    cases side (L.row i) <;> simp
  simp [h]

theorem weight (t : ℕ) {i j : I} {a : P} (h : L.arc i j a) :
    L.level B t (L.enter B j a) = L.level B t (L.exit B i a) + t := by
  rw [L.atEntry,L.atExit]
  have g := L.next i j a h
  have r := L.bound j
  unfold offset inner
  rw [g,Nat.succ_mul,Nat.add_sub_cancel]
  split
  · have z : 0<L.row i := by omega
    have eq : (L.row i-1)*B.D+B.D = L.row i*B.D := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel z]
    omega
  · rw [show L.row i=0 by omega];simp

theorem rises (ht : 0<t) {u v : L.Vert W} (e : L.Edge B u v) :
    L.level B t u < L.level B t v := by
  cases e with
  | @normal i x y h s g =>
    simp only [level,idx,put,loc,ite_eq_left h,s,ite_true]
    exact Nat.add_lt_add_left (B.graph.up x y g) _
  | @reversed i x y h s g =>
    have := B.graph.up y x g
    have := B.bound x
    simp only [level,idx,put,loc,ite_eq_left h,s,Bool.false_eq_true,ite_false]
    omega
  | seam h => rw [L.weight B t h];omega

def graph (ht : 0<t) : Weighted (L.Vert W) := ⟨L.Edge B,L.level B t,fun _ _ => L.rises B ht⟩

theorem boundLevel (t : ℕ) (v : L.Vert W) :
    L.level B t v ≤ N*t+(N-1)*B.D := by
  have h := L.bound (L.idx v)
  have f := Nat.mul_le_mul_right t h
  have g := Nat.mul_le_mul_right B.D (Nat.sub_le_sub_right h 1)
  have a := B.bound (L.loc v)
  unfold level offset
  by_cases i : L.inner (L.idx v)
  · obtain ⟨u,w⟩ := i
    have p := Nat.mul_le_mul_right B.D (show L.row (L.idx v) ≤ N-1 by omega)
    have eq : (L.row (L.idx v)-1)*B.D+B.D = L.row (L.idx v)*B.D := by
      rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel u]
    rw [ite_eq_left (show L.inner (L.idx v) from ⟨u,w⟩)];split <;> omega
  rw [ite_eq_right i];omega
end Layout
end Ports
end
