import Directed.RoutePay
namespace Directed.Routes
open Finset Potential
variable {V : Type} [Fintype V] [LinearOrder V] {G : V → V → Prop} [DecidableRel G]
    {U : Finset V} {a b : V} {B : ℚ} {f : V × V → ℚ} {R : ℚ} {x : V → ℚ}

open Poly Height
abbrev Key (V : Type) [Fintype V] := Word (Fintype.card V+1)
variable (G U a b B) (p : Plan V)

def E (k : Key V) := entry G U a b (Emit.index V) k
def C (k : Key V) := charge G U a b B (Emit.index V) k

def blocks (T : Finset (Key V)) (x : V → ℚ) :=
  ∀ u : V → ℚ, (∀ j, 0 ≤ u j) → (∀ i ∈ T, dot (E G U a b i) u ≤ C G U a b B i) →
    dot Emit.objective u ≤ dot Emit.objective x

def masks :=
  extract G a b (Fintype.card V ^ 2 + 1) (flow G U p.2) (goal G a p.2)

def pool :=
  (univ.image (fun i : V => Emit.label (Emit.index V) false {i})) ∪
    ((masks G U a b p).toFinset.image (Emit.label (Emit.index V) true))

def maximum (n : ℕ) := n+(n^2+1)

theorem pool_size :
    (pool G U a b p).card ≤ maximum (Fintype.card V) := by
  have le (k : ℕ) (f : V × V → ℚ) (r : ℚ) : (extract G a b k f r).length ≤ k := by
    induction k generalizing f r with
    | zero => exact le_rfl
    | succ k ih =>
      rw [extract]; split
      · exact Nat.succ_le_succ (ih _ _)
      exact Nat.zero_le _
  apply (card_union_le ..).trans
  exact Nat.add_le_add (card_image_le.trans_eq card_univ)
    (card_image_le.trans ((List.toFinset_card_le _).trans (le _ _ _)))

theorem lookup (i : V ⊕ ↥(rowSet G U a b)) :
    let k := Emit.labels (Emit.index V) (rowSet G U a b) i
    E G U a b k = Maker.matrix (rowSet G U a b) i ∧
    C G U a b B k = Maker.rhs (rowSet G U a b) B i := by
  constructor
  · funext j
    rw [E,entry,Emit.row_sum]
    simp only [EmbeddingLike.apply_eq_iff_eq,sum_ite_eq,mem_univ,↓reduceIte]
    cases i <;> rfl
  rw [C,Potential.charge,Emit.row_sum]
  simp only [EmbeddingLike.apply_eq_iff_eq,sum_ite_eq,mem_univ,↓reduceIte]
  rfl

theorem source (h : Valid G U a b B p) : blocks G U a b B (pool G U a b p) (price p.1) := by
  intro u n rows
  rw [← cost_eq,h.2.2]
  refine cover h.2.1 n (fun i => ?_) ?_
  · have r := rows (Emit.label (Emit.index V) false {i})
      (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))
    let j : V ⊕ ↥(rowSet G U a b) := .inl i
    have e := lookup G U a b B j
    rw [show Emit.label (Emit.index V) false {i} = Emit.labels (Emit.index V) (rowSet G U a b) j from rfl,
      e.1,e.2] at r
    simpa [j,dot,Maker.matrix,Maker.rhs,ite_mul] using r
  have sz : (arcs (flow G U p.2)).card < Fintype.card V ^ 2 + 1 :=
    Nat.lt_succ_of_le ((card_le_univ _).trans_eq (by rw [Fintype.card_prod,sq]))
  obtain ⟨_,f,m⟩ := extracted (funded (a:=a) h.2.1) (fun _ => sz)
  apply m u n
  intro S hs
  have r := rows (Emit.label (Emit.index V) true S)
    (mem_union_right _ (mem_image_of_mem _ (List.mem_toFinset.mpr hs)))
  let j : V ⊕ ↥(rowSet G U a b) := .inr ⟨S,f S hs⟩
  have e := lookup G U a b B j
  rw [show Emit.label (Emit.index V) true S = Emit.labels (Emit.index V) (rowSet G U a b) j from rfl,
    e.1,e.2] at r
  simpa [j,dot,Maker.matrix,Maker.rhs,ite_mul,sum_ite_mem,sum_neg_distrib] using r
end Directed.Routes
