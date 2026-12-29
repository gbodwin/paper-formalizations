import BlockSize

/-! Indexed rational refinement. A measured value contains its result and
the number of arithmetic, comparison, Boolean, selection and table primitives.
Finite sums start at zero. Counters and proofs are instrumentation. -/
open Finset
namespace GraphRegularity.RefineRun
open GraphRegularity.Uniform
abbrev Measured (X : Type) := X × ℕ
abbrev Table (V : Type) := V × V → ℚ
variable {I V J X Y Z : Type} {n : ℕ}

def load (f : I → X) (i : I) : Measured X := (f i,1)
def unary (g : X → Y) (x : Measured X) : Measured Y := (g x.1,x.2+1)
def binary (g : X → Y → Z) (x : Measured X) (y : Measured Y) : Measured Z :=
  (g x.1 y.1,x.2+y.2+1)
def keep (c : Measured Bool) (x : Measured ℚ) := binary (fun b a => if b then a else 0) c x
def addUp [Fintype I] (f : I → Measured ℚ) : Measured ℚ :=
  ∑ i, let x := f i; (x.1,x.2+1)

/-- Cache one result per index. Each slot costs one lookup of the
enumeration, one write and one subsequent read of the measured pair. -/
def tab [Fintype I] (e : I ≃ Fin n) (f : I → Measured X) : Measured (I → X) :=
  let v := Vector.ofFn (fun j => f (e.symm j))
  (fun i => (v[e i]).1, ∑ i : I, ((v[e i]).2 + 3))

theorem tab_eq [Fintype I] (e : I ≃ Fin n) (f : I → Measured X) (i : I) :
    (tab e f).1 i = (f i).1 := by simp [tab]

theorem tab_cost [Fintype I] (e : I ≃ Fin n) (f : I → Measured X) {c : ℕ}
    (h : ∀ i, (f i).2 = c) :
    (tab e f).2 = Fintype.card I * (c+3) := by simp [tab,h]

def pairs (e : I ≃ Fin n) : I × I ≃ Fin (n*n) :=
  (Equiv.prodCongr e e).trans finProdFinEquiv

def atCell [DecidableEq J] (f : V → J) (b : J × J) (p : V × V) : Measured Bool :=
  binary Bool.and (unary (fun i => decide (i = b.1)) (load f p.1))
    (unary (fun i => decide (i = b.2)) (load f p.2))

theorem atCell_eq [DecidableEq J] (f : V → J) (b : J × J) (p : V × V) :
    (atCell f b p).1 = true ↔ (f p.1,f p.2) = b := by
  change (decide (f p.1 = b.1) && decide (f p.2 = b.2)) = true ↔ _
  simp [Prod.ext_iff]

variable [Fintype V] [DecidableEq J]

def row (A : Table V) (α : ℚ) (i : V) : Measured ℚ :=
  binary (· + ·) (addUp fun j => load A (i,j)) (α,0)
def numerator (A : Table V) (f : V → J) (b : J × J) : Measured ℚ :=
  addUp fun p => keep (atCell f b p) (load A p)
def product (d : V → ℚ) (p : V × V) : Measured ℚ :=
  binary (· * ·) (load d p.1) (load d p.2)
def denominator (d : V → ℚ) (f : V → J) (b : J × J) : Measured ℚ :=
  addUp fun p => keep (atCell f b p) (product d p)

def entry (A : Table V) (d : V → ℚ) (f : V → J) (p : V × V) : Measured ℚ :=
  let left := load f p.1
  let right := load f p.2
  let b := (left.1,right.1)
  let ratio := binary (· / ·) (numerator A f b) (denominator d f b)
  let result := binary (· - ·) (load A p) (binary (· * ·) (product d p) ratio)
  (result.1,left.2+right.2+result.2)

def residual (e : V ≃ Fin n) (A : Table V) (α : ℚ) (f : V → J) : Measured (Table V) :=
  let d := tab e (row A α)
  let R := tab (pairs e) (entry A d.1 f)
  (R.1,d.2+R.2)

def localQuery (e : V ≃ Fin n) (R : Table V) (f : V → J) (b : J × J) : Measured (Table V) :=
  tab (pairs e) fun p => keep (atCell f b p) (load R p)

def readCut (R : Table V) (C : Cut V) : Measured ℚ :=
  unary abs (addUp fun p => keep
    (binary Bool.and (load C.1 p.1) (load C.2 p.2)) (load R p))

theorem row_cost (A : Table V) (α : ℚ) (i : V) :
    (row A α i).2 = Fintype.card V * 2 + 1 := by
  simp [row,binary,addUp,load,Prod.snd_sum]

theorem entry_cost (A : Table V) (d : V → ℚ) (f : V → J) (p : V × V) :
    (entry A d f p).2 = Fintype.card V * Fintype.card V * 18 + 9 := by
  simp [entry,binary,numerator,denominator,addUp,keep,product,atCell,unary,load,Prod.snd_sum]
  ring

def base (n : ℕ) := n*(n*2+1+3) + n*n*(n*n*18+9+3)
theorem residual_cost (e : V ≃ Fin n) (A : Table V) (α : ℚ) (f : V → J) :
    (residual e A α f).2 = base (Fintype.card V) := by
  unfold residual base
  dsimp only
  rw [tab_cost _ _ (row_cost _ _),tab_cost _ _ (entry_cost _ _ _),Fintype.card_prod]

theorem local_cost (e : V ≃ Fin n) (R : Table V) (f : V → J) (b : J × J) :
    (localQuery e R f b).2 = Fintype.card V * Fintype.card V * 10 := by
  unfold localQuery
  rw [← Fintype.card_prod]
  exact tab_cost _ _ (c:=7) (fun _ => rfl)

theorem read_cost (R : Table V) (C : Cut V) :
    (readCut R C).2 = Fintype.card V * Fintype.card V * 6 + 1 := by
  simp [readCut,unary,binary,keep,addUp,load,Prod.snd_sum]

end GraphRegularity.RefineRun
