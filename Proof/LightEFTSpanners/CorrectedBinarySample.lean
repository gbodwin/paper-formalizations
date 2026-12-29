import LightEFTSpanners.CorrectedBinaryQuery

/-! Materialize one sample from four stored membership matrices and a
stored table of encoded weights, with no set-oracle calls in the decoder.
The initial conversion of the tables is a separate preparation stage. -/
namespace LightEFTSpanners.Raw.Binary
open RationalDistance CorrectedRuntime
variable {n b : ℕ}

abbrev Grid (n : ℕ) (α : Type) := Vector (Vector α n) n
abbrev Mask (n : ℕ) := Grid n Bool
abbrev Weights (n : ℕ) := Grid n Fraction

def grid {α : Type} (g : Key n → α) : Grid n α :=
  Vector.ofFn fun u => Vector.ofFn fun v => g s(u,v)

def flags (S : Finset (Key n)) := grid fun e => decide (e ∈ S)
def weights (w : Key n → ℚ) := grid fun e => encode (w e)

def get {α : Type} (t : Grid n α) (u v : Fin n) := t[u.val][v.val]

theorem get_grid {α : Type} (g : Key n → α) (u v : Fin n) :
    get (grid g) u v = g s(u,v) := by simp [get,grid]

def entry (Q E T S : Mask n) (w : Weights n) (u v : Fin n) : Cell :=
  if (get T u v || (get S u v && get E u v && !get Q u v)) && decide (u ≠ v)
    then some (get w u v) else none

/-- Per cell pay five reads, four Boolean operations, a diagonal test,
a branch, copies and loop control. Include matrix and row allocations. -/
def buildSlots (n : ℕ) := 1+n*(2+n*16)

def build (W : ℕ) (Q E T S : Mask n) (w : Weights n) : Matrix n × ℕ :=
  (Vector.ofFn fun u => Vector.ofFn fun v => entry Q E T S w u v,
    buildSlots n * arithmeticFee W)

theorem build_eq (W : ℕ) (Q E T S : Finset (Key n)) (w : Key n → ℚ) :
    (build W (flags Q) (flags E) (flags T) (flags S) (weights w)).1 =
      matrix (sampled Q E T S) w := by
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  simp only [build,Vector.getElem_ofFn,entry,weights,flags,get_grid,matrix]
  have h : ∀ u v : Fin n, (sampled Q E T S).Adj u v ↔
      (s(u,v) ∈ T ∨ s(u,v) ∈ S ∧ s(u,v) ∈ E ∧ s(u,v) ∉ Q) ∧ u ≠ v := by
    intro u v
    change (s(u,v) ∈ T ∪ (S ∩ (E \ Q)) ∧ u ≠ v) ↔ _
    simp only [Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
  simp [h,and_assoc]

def check (W : ℕ) (Q E T S : Mask n) (w : Weights n) (u v : Fin n) (stretch : Fraction) :=
  let M := build W Q E T S w
  let t := times W stretch (get w u v)
  let z := short W M.1 u v t.1
  (z.1,M.2+2*arithmeticFee W+z.2)

def checkSlots (n : ℕ) := buildSlots n + 2 + distanceBudget n

theorem check_spec {xs : List (Row n)} {k : ℕ} {eps : ℚ} (hv : Valid xs) (he : Encoded xs b)
    (hk : k < 2^b) (heps : Fits b eps)
    (Q E T S : Finset (Key n)) (u v : Fin n) :
    let W := width n b
    let t := introStretch eps k
    let z := check W (flags Q) (flags E) (flags T) (flags S) (weights (weight xs)) u v (encode t)
    z.1 = (coveredWork (sampled Q E T S) (weight xs) (weight_nonneg hv) t s(u,v)).1 ∧
      z.2 = checkSlots n * arithmeticFee W := by
  have h := query_spec (sampled Q E T S) hv he hk heps u v
  have ht : Fits (width n b) (introStretch eps k) :=
    (Fits.stretch heps hk he.1).widen (by unfold width; omega)
  have hw : Fits (width n b) (weight xs s(u,v)) :=
    (encoded_weight hv he _).widen (by unfold width; omega)
  have hm := (times_spec ht hw).1
  simp only [check,build_eq]
  simp only [weights,get_grid,hm,coveredWork,Sym2.lift_mk,shortTestWork_value]
  obtain ⟨_,ha,hc⟩ := h
  rw [ha,hc]
  simp only [build,checkSlots,add_mul,and_self]

end LightEFTSpanners.Raw.Binary
