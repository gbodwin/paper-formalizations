import PathDiscrepancy.ArcMass
import PathDiscrepancy.DilateMass
namespace PathDiscrepancy.Window
open Ordered Finset Grid PathDiscrepancy.Directed
variable {X : Type*} [DecidableEq X] {P : Finset ℕ} {n k d c : ℕ}
variable {R : Type*} [Field R] [LinearOrder R] [Fintype X]
variable {G : Finset (X × X)} {l : X → ℕ}

def directedLower (R : Type*) [Field R] [LinearOrder R] (G : Finset (X × X))
    (l : X → ℕ) (loss : ℕ) : Prop :=
  ∃ (w : Arc (X × Bool) → R) (T : X × Bool → X × Bool → List (Arc (X × Bool))),
    (∀ e ∈ oriented (graph G l), 0 < w e) ∧
    (∀ x y, UniqueShortest (oriented (graph G l)) w x (T x y) y) ∧
    RMS.Lower univ univ (fun e : (X × Bool) × (X × Bool) => (vertices (T e.1 e.2) e.2).toFinset)
      (Fintype.card (X × Bool)) loss ∧
    RMS.Lower univ (oriented (graph G l)) (fun e : (X × Bool) × (X × Bool) => (T e.1 e.2).toFinset)
      (Fintype.card (X × Bool)) loss

variable [IsStrictOrderedRing R]

theorem finish_arcs (pos : 0 < k) (kn : 0 < Fintype.card (X × Bool))
    (many : n*(k+1) ≤ P.card) (wide : n ≤ (1024*k*(4*d))^2)
    (scale : Fintype.card (X × Bool) ≤ n*c)
    (hard : arcMass R G l (P.card*d^3) (4608*(16*(2+2)+2)^2)) :
    directedLower R G l (c^5*rmsLoss k) := by
  obtain ⟨w,T,p,_,ht,hv,he⟩ := hard
  have num : (univ : Finset ((X × Bool) × (X × Bool))).card = (Fintype.card (X × Bool))^2 :=
    by rw [card_univ,Fintype.card_prod,pow_two]
  refine ⟨fun e => w e.1 e.2,fun x y => pairs (T x y),
    fun _ h => p _ _ (arc_iff.mp h),fun x y => shortest_arcs p (ht x y),
    ?_,dilate pos kn num many wide scale he⟩
  have row (x y : X × Bool) : vertices (pairs (T x y)) y = T x y :=
    (to_arcs (ht x y).1).2
  simp only [row]
  exact dilate pos kn num many wide scale hv

end PathDiscrepancy.Window
