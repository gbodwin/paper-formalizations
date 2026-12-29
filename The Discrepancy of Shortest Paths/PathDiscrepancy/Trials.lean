import PathDiscrepancy.ColorTrials
import PathDiscrepancy.NoRepeats

/-! Count row inspections and random bits. The domain consists of explicitly
listed unique shortest paths. Each restriction gets its own trial. -/
namespace PathDiscrepancy
open Finset
universe u
variable {V : Type u} [DecidableEq V]
variable {P C : Finset (List V)} {Y : Finset V} {k : ℕ}

def blocks (ps : List (List V)) (Y : Finset V) (k : ℕ) :=
  (scan ps k (Y.card + 1) Y).1

variable {ps : List (List V)} {U : Finset V} {g d c : ℕ}

theorem vertex_algorithm (tail : UniformTail.{u}) (hc : Undirected ps.toFinset)
    (log : U.card ≤ 2^g) (poly : ps.toFinset.card ≤ U.card^d) (c : ℕ)
    (pos : 0 < k) (size : U.card ≤ k*k) (sub : Y ⊆ U) :
    let C := blocks ps Y k
    (scan ps k (Y.card + 1) Y).2 ≤ (Y.card+1) * ps.length ∧
    (C.disjSum Y).card ≤ k + Y.card ∧
    U.card^c * (failures (C.disjSum Y) ps.toFinset
      (fun b p => linearAnswer Y p.toFinset (vertexColor C Y b))
      (4*k*((d+c)*g+1))).card ≤ 2^(C.disjSum Y).card := by
  obtain ⟨run,bound⟩ := scan_spec (Y := Y) ps pos (Y.card+1) (Nat.lt_succ_self _)
  have h : Cover ps.toFinset Y k (blocks ps Y k) := (run.valid hc pos).1
  have cap := Nat.le_of_mul_le_mul_right
    (h.count.trans ((card_le_card sub).trans size)) pos
  refine ⟨bound,by rw [card_disjSum]; exact Nat.add_le_add_right cap _,?_⟩
  exact high_probability log poly (h.vertex_trial tail hc.1 cap _)

theorem edge_algorithm (tail : UniformTail.{u}) (hc : Undirected ps.toFinset)
    (sub : ∀ p ∈ ps.toFinset, p.toFinset ⊆ U)
    (log : U.card ≤ 2^g) (poly : ps.toFinset.card ≤ U.card^d) (c : ℕ)
    (pos : 0 < k) (size : U.card ≤ k*k) (R : Finset (Sym2 V))
    (real : R ⊆ Edges.ground ps.toFinset) :
    let C := blocks ps U k
    (scan ps k (U.card + 1) U).2 ≤ (U.card+1) * ps.length ∧
    (C.disjSum R).card ≤ k + R.card ∧
    U.card^c * (failures (C.disjSum R) ps.toFinset
      (fun b p => linearAnswer R (Edges.row p) (Edges.edgeColor C R b))
      (8*k*((d+c)*g+1))).card ≤ 2^(C.disjSum R).card := by
  obtain ⟨run,bound⟩ := scan_spec (Y := U) ps pos (U.card+1) (Nat.lt_succ_self _)
  obtain ⟨h,budget⟩ := run.valid hc pos
  have cap := Nat.le_of_mul_le_mul_right (h.count.trans size) pos
  refine ⟨bound,by rw [card_disjSum]; exact Nat.add_le_add_right cap _,?_⟩
  exact high_probability log poly (Edges.edge_trial tail h hc sub cap budget _ R real)

end PathDiscrepancy
