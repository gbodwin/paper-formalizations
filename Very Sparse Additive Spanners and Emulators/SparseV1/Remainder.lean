import SparseV1.Choice
namespace SparseV1.Original
open Finset SimpleGraph
attribute [local instance] Classical.propDecidable

/-- Arbitrarily large complete graphs. Distinct endpoints, cutoff n, one
cluster of size n, strip quota two. The path length stays one. -/
theorem remainder_family (A N : ℕ) :
    ∃ n ≥ N, ∃ (C : Family (Fin n)) (w : Fin n → ℕ) (f : ℕ → Fin n),
      Ranked w ∧ Clustering ⊤ n C ∧ Catalogue ⊤ (pool ⊤ w n) n ∧
      History (pool ⊤ w n) C 2 ∅ ∧ Stopped (pool ⊤ w n) C ∅ 2 ∧
      Best ⊤ w f 0 1 ∧ f 0 ≠ f 1 ∧
      (meet (clean C ∅) (seg f 0 1)).card = 1 ∧ (meet ∅ (seg f 0 1)).card = 0 ∧
      A * (1-0:ℕ) * 2 < (meet (clean C ∅) (seg f 0 1)).card*n := by
  let n := N+2*A+2
  let G : SimpleGraph (Fin n) := ⊤
  let x : Fin n := ⟨0,by unfold n;omega⟩
  let y : Fin n := ⟨1,by unfold n;omega⟩
  have hxy : x ≠ y := by simp [x,y]
  have adj : G.Adj x y := hxy
  obtain ⟨w,hw⟩ := ranked_exists (Fin n)
  obtain ⟨f,hx,hy,t⟩ := best_exists w adj.reachable
  have d : G.dist x y = 1 := by
    exact_mod_cast (adj.reachable.coe_dist_eq_edist.trans (edist_eq_one_iff_adj.mpr adj))
  rw [d] at hy t
  let C : Family (Fin n) := {univ}
  have hc : Clustering G n C := by
    constructor
    · intro c h
      obtain rfl : c = univ := mem_singleton.mp h
      exact ⟨by simp,x,mem_univ _,fun u _ hn => Ne.symm hn⟩
    · simp [C]
    intro u hu
    exact (hu (by simp [C,area])).elim
  have one : (meet (clean C ∅) (seg f 0 1)).card = 1 := by
    simp [C,clean,area,meet,filter_singleton,show (∃ a : ℕ, a ≤ 1) from ⟨0,by decide⟩]
  refine ⟨n,by unfold n;omega,C,w,f,hw,hc,catalogue G hw n,.start,?_,t,by rwa [hx,hy],
    one,by simp [meet],by rw [one];unfold n;omega⟩
  intro P _ bad
  have h : (meet (clean C ∅) P).card ≤ 1 :=
    (card_le_card (show meet (clean C ∅) P ⊆ C from
      fun _ hx => (mem_sdiff.mp (mm.mp hx).1).1)).trans (by simp [C])
  exact (by omega : (meet (clean C ∅) P).card ≠ 2) bad.2
end SparseV1.Original
