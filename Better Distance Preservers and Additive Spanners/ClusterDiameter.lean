import Neighborhood
namespace Better
open Finset
variable {V : Type*} [Fintype V]

theorem symmetrize_preserver (G : SimpleGraph V) {P T : Arcs V}
    (sub : T ⊆ arcs G) (hp : Preserves (arcs G) T P) :
    ∃ H : SimpleGraph V, H ≤ G ∧ (∀ p ∈ P, H.edist p.1 p.2 = G.edist p.1 p.2) ∧
      H.edgeSet.ncard ≤ T.card := by
  classical
  let H : SimpleGraph V := {
    Adj := fun x y => (x,y) ∈ T ∨ (y,x) ∈ T
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun _ h => (mem_arcs.mp (sub (h.elim id id))).ne rfl⟩ }
  have inc : H ≤ G := by
    intro x y h
    exact h.elim (fun m => mem_arcs.mp (sub m)) (fun m => (mem_arcs.mp (sub m)).symm)
  refine ⟨H,inc,?_,?_⟩
  · intro q hq
    refine le_antisymm ?_ (SimpleGraph.edist_anti inc)
    by_cases r : G.Reachable q.1 q.2
    · obtain ⟨w,eq⟩ := r.exists_walk_length_eq_edist
      obtain ⟨u⟩ := Balls.walk_of_edist eq.symm
      obtain ⟨m,sh,⟨v⟩⟩ := hp q hq ⟨_,⟨u⟩⟩
      rw [← eq]
      exact le_trans (walk_bound (H := H) (fun _ _ h => Or.inl h) v) (ENat.natCast_le_natCast.mpr (sh u))
    · rw [SimpleGraph.edist_eq_top_of_not_reachable r]
      exact le_top
  have cover : H.edgeSet ⊆ (fun e : V × V => s(e.1,e.2)) '' (T : Set (V × V)) := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro m
      rcases (H.mem_edgeSet).mp m with h|h
      · exact ⟨(x,y),h,rfl⟩
      · exact ⟨(y,x),h,Sym2.eq_swap⟩
  simpa using (Set.ncard_le_ncard cover).trans Set.ncard_image_le

theorem diameter_arcs (G : SimpleGraph V) (P : Arcs V) (S : Finset V) (d : ℕ)
    (src : Sources P S) (hd : ∀ x ∈ S, ∀ y ∈ S, G.edist x y ≤ d) :
    ∃ T ⊆ arcs G, Preserves (arcs G) T P ∧
      T.card^2 ≤ Fintype.card V*(3*(P.card*S.card*d)+T.card) := by
  classical
  by_cases z : d = 0
  · subst d
    obtain ⟨T,sub,hp,R,⟨L⟩⟩ := labelled (arcs G) P
    have sz : T.card ≤ Fintype.card V := by
      rw [← card_attach,← card_univ]
      apply card_le_card_of_injOn (fun e : ↥T => e.val.2)
      · exact fun _ _ => mem_univ _
      intro e _ f _ eq
      have h := hd _ (src _ (L e).d.property.1) _ (src _ (L f).d.property.1)
      simp only [Nat.cast_zero,nonpos_iff_eq_zero,SimpleGraph.edist_eq_zero_iff] at h
      exact (L e).sameHead (L f) sub h eq
    exact ⟨T,sub,hp,by simpa [sq] using Nat.mul_le_mul_right T.card sz⟩
  have h : Diameter (arcs G) S d := by
    intro x y hx hy
    obtain ⟨m,e,l⟩ := ENat.le_natCast_iff.mp (hd x hx y hy)
    exact ⟨m,l,Balls.walk_of_edist e⟩
  obtain ⟨T,sub,hp,bound⟩ := cluster src h
  refine ⟨T,sub,hp,bound.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right ?_ _))⟩
  exact (Nat.mul_le_mul_left P.card (Nat.mul_le_mul_left S.card
    (show 2*d+1 ≤ 3*d by omega))).trans (by ring_nf;exact le_rfl)

theorem cluster_rate {n k m : ℕ} (h : m^2 ≤ n*(3*k+m)) :
    (m:ℝ) ≤ 3*((n:ℝ)+((n:ℝ)*k)^(1/2:ℝ)) := by
  have hh : (m:ℝ)^2 ≤ (n:ℝ)*(3*k+m) := by exact_mod_cast h
  let r := ((n:ℝ)*k)^(1/2:ℝ)
  have hr : 0 ≤ r := by unfold r;positivity
  have sqr : r^2 = (n:ℝ)*k := by
    unfold r
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  by_contra! gt
  change 3*((n:ℝ)+r) < m at gt
  nlinarith [sq_nonneg ((m:ℝ)-n),mul_self_lt_mul_self (by positivity) gt,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hr]

/-- Undirected Lemma 8, including zero diameter and unreachable demands. -/
theorem lemma_eight (G : SimpleGraph V) (P : Finset (V × V)) (S : Finset V) (d : ℕ)
    (src : ∀ p ∈ P, p.1 ∈ S) (hd : ∀ x ∈ S, ∀ y ∈ S, G.edist x y ≤ d) :
    ∃ H : SimpleGraph V, H ≤ G ∧ (∀ p ∈ P, H.edist p.1 p.2 = G.edist p.1 p.2) ∧
      (H.edgeSet.ncard:ℝ) ≤ 3*((Fintype.card V:ℝ)+
        ((Fintype.card V:ℝ)*((P.card*S.card*d:ℕ):ℝ))^(1/2:ℝ)) := by
  obtain ⟨T,sub,hp,bd⟩ := diameter_arcs G P S d src hd
  obtain ⟨H,inc,dist,sz⟩ := symmetrize_preserver G sub hp
  exact ⟨H,inc,dist,(Nat.cast_le.mpr sz).trans (cluster_rate bd)⟩
end Better
