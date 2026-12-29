import PartialEFT.Complexity
import PartialEFT.Lower

namespace PartialEFT
open Graph Finset
open scoped ENNReal
variable {V E : Type} [LinearOrder E] {H : Finset E} {B : Finset (E × E)}
  {r : ℕ} {G : Graph V E}

/-- Definition 2. Present a cycle starting at its last edge in the order.
The witnessing block can be anywhere in the cycle. -/
def Blocking (G : Graph V E) (H : Finset E) (B : Finset (E × E)) (r : ℕ) : Prop :=
  (∀ z ∈ B, z.1 ∈ H ∧ z.2 ∈ H ∧ z.2 < z.1) ∧
  ∀ e ∈ H, ∀ s t, G.Link e s t → ∀ p, G.Walk s t p → G.Simple s t p →
    p.length < r → (∀ d ∈ p, d ∈ H ∧ d < e) → ¬ Free B (e::p)

theorem blocking (h : G.Strong H B r) : Blocking G H B r := by
  refine ⟨h.1,?_⟩
  intro e he s t l p i j k m a
  obtain ⟨d,hd,b⟩ := h.2 e he s t l p i j k m
  exact a e (by simp) d (by simp [hd]) b

/-- A literal 2-gon as in lines 900–902, allowing reuse of a line. -/
def LiteralTwo {L R : Type} (rel : L → R → Prop) :=
  ∃ x y, x ≠ y ∧ (∃ i, rel x i ∧ rel y i) ∧ ∃ j, rel y j ∧ rel x j

theorem literal_fails {L R : Type} {rel : L → R → Prop} {x y : L} {i : R}
    (ne : x ≠ y) (a : rel x i) (b : rel y i) : LiteralTwo rel :=
  ⟨x,y,ne,⟨i,a,b⟩,i,b,a⟩

/-- Three edges, two blocks, one repeated deletion. -/
theorem repeated_deletion :
    let D : Finset ℕ := {0,1,2}
    let C : Finset (ℕ × ℕ) := {(2,0),(2,1)}
    (D \ C.image Prod.fst).card > D.card - C.card := by decide

/-- In the eight equally likely subsets, each block occurs twice and
their intersection occurs once. Independence would give 8 = 4. -/
theorem dependent :
    let S := ({0,1,2} : Finset ℕ).powerset
    let A := S.filter (fun D => 2 ∈ D ∧ 0 ∈ D)
    let B := S.filter (fun D => 2 ∈ D ∧ 1 ∈ D)
    A.card = 2 ∧ B.card = 2 ∧ (A ∩ B).card = 1 ∧
      (A ∩ B).card * S.card ≠ A.card * B.card := by decide

/-- Executable regression with two disjoint length-two bypasses of edge 4. -/
def demo : Graph (Fin 4) (Fin 5) where
  left i := ([0,1,0,2,0] : List (Fin 4)).get i
  right i := ([1,3,2,3,3] : List (Fin 4)).get i
  loopless := by decide
  simple := by decide

omit [LinearOrder E] in
theorem algorithm [Fintype E] [Fintype V] [LinearOrder V] {k f : ℕ}
    (G : Graph V E) (w : E → ℝ≥0∞) (hn : 0 < Fintype.card V)
    (hk : 0 < k) (hf : 0 < f) (D : Finset E) :
    letI := weightOrder w
    let z := G.run (2*k-1) f D
    G.EFT w D z.1 f (2*k-1) ∧ Size (Fintype.card V) z.1.card k ((2*k-1)*f) ∧
      z.2 ≤ D.card^2 ∧
      G.visits (2*k-1) f D ≤ D.card^2 * layerBound (Fintype.card V) D.card := by
  let _ := weightOrder w
  obtain ⟨a,b,c⟩ := G.theorem16 (sorted w) hn hk hf D
  exact ⟨a,b,c,G.polynomial _ _ _⟩

end PartialEFT
