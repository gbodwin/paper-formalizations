import VFTSpanners.EdgeMain
import VFTSpanners.ExactLimitation

namespace VFTSpanners
open SimpleGraph Finset
attribute [local instance] Classical.propDecidable

theorem extremal_one_zero (g : ℕ) : extremalEdges 1 g = 0 := by
  obtain ⟨G,_,h⟩ := exists_extremal_graph 1 g
  have hc := G.card_edgeFinset_le_card_choose_two
  rw [h,Fintype.card_fin] at hc
  exact Nat.eq_zero_of_le_zero (by simpa using hc)

theorem nonempty_of_walk {V : Type*} [Fintype V] {H : SimpleGraph V} {x y : V}
    (hne : x ≠ y) (p : H.Walk x y) : 0 < H.edgeFinset.card := by
  cases p with
  | nil => exact (hne rfl).elim
  | cons h p => exact card_pos.mpr ⟨_,mem_edgeFinset.mpr (H.mem_edgeSet.mpr h)⟩

/-- Taking the argument of b literally at f=n makes the asserted size
bound vanish for unbounded n, even for the actual greedy outputs. -/
theorem literal_dense_obstruction (n k C : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) :
    let G := (⊤ : SimpleGraph (Fin n))
    let rhs := C*n^2*extremalEdges (n/n) (k+1)
    rhs < (greedyOutput G (fun _ => 1) k n).edgeFinset.card ∧
    rhs < (edgeGreedyOutput G (fun _ => 1) k n).edgeFinset.card := by
  intro G rhs
  have hz : rhs = 0 := by simp [rhs,Nat.div_self (by omega : 0 < n),extremal_one_zero]
  rw [hz]
  let u : Fin n := ⟨0,by omega⟩
  let v : Fin n := ⟨1,by omega⟩
  have hne : u ≠ v := by simp [u,v]
  have ha : G.Adj u v := hne
  obtain ⟨p,_,_⟩ := (greedy_isVFTSpanner G (fun _ => 1) k n hk (by simp)).2
    ∅ (by simp) u v ha.toWalk (by simp [Avoids])
  obtain ⟨q,_,_⟩ := (greedy_isEFTSpanner G (fun _ => 1) k n hk (by simp)).2
    ∅ (by simp) u v ha.toWalk (by simp [EdgeAvoids])
  exact ⟨nonempty_of_walk hne p,nonempty_of_walk hne q⟩

/-- The matching lower example also works with the pre-existing upper
theorem's max-2 convention throughout the meaningful dense range f ≤ n. -/
theorem limitation_rounded (n k f : ℕ) (hn : 2 ≤ n) (hf : 1 ≤ f) (hfn : f ≤ n) :
    ∃ (H : SimpleGraph (Fin n)) (B : Finset (Sym2 (Fin n) × Sym2 (Fin n))),
      f^2 * extremalEdges (max 2 (n/f)) (k+1) ≤ 9 * H.edgeFinset.card ∧
      IsEdgeBlockingSet H (k+1) B ∧ B.card ≤ f*H.edgeFinset.card := by
  by_cases h : 2 ≤ n/f
  · rw [max_eq_right h]
    exact edge_blocking_limitation_all_n n k f hf
  rw [max_eq_left (by omega : n/f ≤ 2)]
  obtain ⟨H,B,he,hB,hc⟩ := limitation_construction n 2 (f/2) (k+1) (by omega)
  refine ⟨H,B,?_,hB,hc.trans (Nat.mul_le_mul_right _ (by omega))⟩
  rw [he]
  have hf2 : 2 ≤ f := by
    by_contra! hl
    rw [show f = 1 by omega,Nat.div_one] at h
    contradiction
  have hs := Nat.pow_le_pow_left (show f ≤ 3*(f/2) by omega) 2
  exact (Nat.mul_le_mul_right _ hs).trans (by ring_nf; exact le_rfl)

end VFTSpanners
