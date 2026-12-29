import Weighted
import Split
import ExactFamily

/-! Consume the reductions against the actual distance definitions. -/
namespace Review
open SimpleGraph
open scoped Classical
noncomputable section
variable {n : ℕ}

def costs (H : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (x y : Fin n) :=
  Set.range (fun p : H.Walk x y ↦ (p.edges.map w).sum)

/-- Same vertex set and arbitrary new edges. Distance on reachable pairs
is the infimum of the costs of all walks. -/
def Approx (G H : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (e : ℝ) :=
  (∀ a ∈ H.edgeSet, 0 ≤ w a) ∧
  ∀ x y, (G.edist x y = ⊤ ↔ IsEmpty (H.Walk x y)) ∧
    ∀ d : ℕ, G.edist x y = ↑d → |sInf (costs H w x y) - (d:ℝ)| ≤ e

theorem convert {G H : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ℝ} {e b : ℝ}
    (a : Approx G H w e) (slack : e < b) : Emulator.Models G H w b := by
  refine ⟨a.1,?_,?_⟩
  · intro x y d hd
    have pos : Nonempty (H.Walk x y) := not_isEmpty_iff.mp
      (fun hempty ↦ ENat.natCast_ne_top d (hd.symm.trans ((a.2 x y).1.mpr hempty)))
    have le := (abs_le.mp ((a.2 x y).2 d hd)).2
    obtain ⟨_,⟨p,rfl⟩,h⟩ := exists_lt_of_csInf_lt
      (show (costs H w x y).Nonempty from Set.range_nonempty _)
      (show sInf (costs H w x y) < d+b by linarith)
    exact ⟨p,h.le⟩
  · intro x y p
    have fin : G.edist x y ≠ ⊤ := fun h ↦ ((a.2 x y).1.mp h).false p
    obtain ⟨d,hd⟩ := ENat.ne_top_iff_exists.mp fin
    have bounded : BddBelow (costs H w x y) := by
      refine ⟨0,?_⟩
      rintro _ ⟨q,rfl⟩
      apply List.sum_nonneg
      intro t ht
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
      exact a.1 _ (q.edges_subset_edgeSet hz)
    have u : sInf (costs H w x y) ≤ (p.edges.map w).sum := csInf_le bounded ⟨p,rfl⟩
    exact ⟨d,hd.symm,by linarith [(abs_le.mp ((a.2 x y).2 d hd.symm)).1]⟩

/-- The emulator consequence with any subpolynomial additive error
schedule and arbitrary sparsity multiplier. -/
theorem no_sparse_emulator (ε : ℝ) (hε : 0 < ε) (E : ℕ → ℝ)
    (slow : ∀ a : ℝ, 0 < a → ∃ N : ℕ, ∀ n ≥ N, E n ≤ (n:ℝ)^a)
    (C : ℝ) (hC : 0 ≤ C) (N : ℕ) :
    ∃ n ≥ N, ∃ G : SimpleGraph (Fin n), ∀ H : SimpleGraph (Fin n),
      (Nat.card H.edgeSet : ℝ) ≤ C*(n:ℝ)^(4/3-ε) →
      ∀ w : Sym2 (Fin n) → ℝ, ¬ Approx G H w (E n) := by
  obtain ⟨δ,hδ,hard⟩ := Emulator.emulator_lower ε hε
  obtain ⟨i,hi⟩ := slow (δ/2) (by positivity)
  obtain ⟨n,hn,G,bad⟩ := hard C hC (N+i+2)
  have h : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have lt := Real.rpow_lt_rpow_of_exponent_lt h (by linarith : δ/2 < δ)
  exact ⟨n,by omega,G,fun H cap w yes ↦ bad H w cap
    (convert yes ((hi n (by omega)).trans_lt lt))⟩

end
end Review
