import PathDiscrepancy.SplitMass

namespace PathDiscrepancy.Window
open Ordered Finset Grid
variable {X J : Type*} [DecidableEq X] [Fintype J] {P : Finset ℕ}
  {n N k d c : ℕ} {U : Finset X} {table : J → Finset X}

theorem dilate (pos : 0 < k) (kn : 0 < N) (num : (univ : Finset J).card = N^2)
    (many : n*(k+1) ≤ P.card) (wide : n ≤ (1024*k*(4*d))^2)
    (scale : N ≤ n*c)
    (hard : ∃ Y ⊆ U, ∀ b, P.card*d^3 ≤ 4608*(16*(2+2)+2)^2 * RMS.squares univ table Y b) :
    RMS.Lower univ U table N (c^5*rmsLoss k) := by
  obtain ⟨Y,sub,low⟩ := hard
  refine ⟨by rw [num]; exact Nat.pow_pos kn,Y,sub,fun b => ?_⟩
  rw [num]
  calc
    _ ≤ (n*c)*((n*c)^2)^2 := Nat.mul_le_mul scale
      (Nat.pow_le_pow_left (Nat.pow_le_pow_left scale _) _)
    _ = c^5*(n*(n^2)^2) := by ring
    _ ≤ c^5*(rmsLoss k * (RMS.squares univ table Y b)^2) :=
      Nat.mul_le_mul_left _ (full_rate pos (low b) many wide)
    _ = _ := by rw [mul_assoc]

variable {R : Type*} [Field R] [LinearOrder R] [Fintype X]
variable {G : Finset (X × X)} {l : X → ℕ}

def splitLower (R : Type*) [Field R] [LinearOrder R] (G : Finset (X × X))
    (l : X → ℕ) (loss : ℕ) : Prop :=
  ∃ (w : X × Bool → X × Bool → R) (T : X × Bool → X × Bool → List (X × Bool)),
    (∀ x y, graph G l x y → 0 < w x y) ∧ (∀ x y, w x y = w y x) ∧
    (∀ x y, uniqueSimple (graph G l) w x y (T x y)) ∧
    RMS.Lower univ univ (vertexSet T) (Fintype.card (X × Bool)) loss ∧
    RMS.Lower univ (splitEdges univ G l) (edgeSet T) (Fintype.card (X × Bool)) loss

theorem finish_split (pos : 0 < k) (kn : 0 < Fintype.card (X × Bool))
    (many : n*(k+1) ≤ P.card) (wide : n ≤ (1024*k*(4*d))^2)
    (scale : Fintype.card (X × Bool) ≤ n*c)
    (hard : splitMass R G l (P.card*d^3) (4608*(16*(2+2)+2)^2)) :
    splitLower R G l (c^5*rmsLoss k) := by
  obtain ⟨w,T,p,s,ht,hv,he⟩ := hard
  have num : (univ : Finset ((X × Bool) × (X × Bool))).card = (Fintype.card (X × Bool))^2 :=
    by rw [card_univ,Fintype.card_prod,pow_two]
  exact ⟨w,T,p,s,ht,dilate pos kn num many wide scale hv,dilate pos kn num many wide scale he⟩

end PathDiscrepancy.Window
