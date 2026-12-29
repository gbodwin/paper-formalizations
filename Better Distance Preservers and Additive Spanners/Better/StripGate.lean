import Better.StripSize
namespace Better.Balls.Strip
open Finset
variable {l w r : ℕ} {p : Bool}

theorem twin_le {V : Type*} [Fintype V] {G : SimpleGraph V} {z z' x : V}
    (ne : z ≠ x) (twin : ∀ u, G.Adj z u → G.Adj z' u ∨ z' = u) :
    G.edist z' x ≤ G.edist z x := by
  by_cases h : G.Reachable z x
  · obtain ⟨v,hv⟩ := h.exists_walk_length_eq_edist
    obtain ⟨t⟩ := walk_of_edist hv.symm
    have pos : 0 < v.length := by
      by_contra! bad
      exact ne (t.first.symm.trans (by rw [← Nat.eq_zero_of_le_zero bad,t.last]))
    have a : G.edist z' (t.atV 1) ≤ ↑(1:ℕ) := by
      rw [Nat.cast_one,SimpleGraph.edist_le_one_iff_adj_or_eq]
      apply twin
      have step := mem_arcs.mp (t.step 0 pos)
      rwa [t.first] at step
    rw [← hv]
    exact combine a (walk_bound (fun _ _ e => mem_arcs.mp e) (t.post 1 pos)) (by omega)
  rw [SimpleGraph.edist_eq_top_of_not_reachable h]
  exact le_top

theorem twin {S : Finset (Node l w)} (z z' x : ↥S)
    (eq : z.val.1 = z'.val.1) (ne : z ≠ x) :
    ((net true l w).induce (S : Set _)).edist z' x ≤
    ((net true l w).induce (S : Set _)).edist z x := by
  apply twin_le ne
  intro u h
  rcases SimpleGraph.induce_adj.mp h with ⟨same,_⟩|⟨step,_⟩
  · have a := eq.symm.trans same
    by_cases b : z'.val.2 = u.val.2
    · exact .inr (Subtype.ext (Prod.ext a b))
    exact .inl (SimpleGraph.induce_adj.mpr (.inl ⟨a,b⟩))
  rw [eq] at step
  exact .inl (SimpleGraph.induce_adj.mpr (.inr ⟨step,.inl rfl⟩))

/-- An arbitrarily thick intermediate layer needs just one representative
per side when consecutive layers have complete joins. -/
theorem complete_screen (c : Node l w) (hr : 2 ≤ r) {e : ℕ} (he : 2 ≤ e) :
    Screen (net true l w) c r e := by
  classical
  let G := net true l w
  let S := ball G c (2*r)
  let T := rim G S c (r+1)
  have coords (z : ↥S) (hz : z ∈ T) :
      z.val.1.val = c.1.val+(r+1) ∨ c.1.val = z.val.1.val+(r+1) := by
    have d : G.edist c z.val = ↑(r+1 : ℕ) := (mem_filter.mp hz).2
    obtain ⟨a,b,_⟩ := movement d.le
    by_contra! bad
    have small : G.edist c z.val ≤ r := nearby (by omega) (by omega) (by omega) (.inl rfl)
    rw [d,ENat.natCast_le_natCast] at small
    omega
  have distinct (z : ↥S) (hz : z ∈ T) (v : ↥S)
      (d : G.edist c v.val ≤ r ∨ ↑(2*r : ℕ) ≤ G.edist c v.val) : z ≠ v := by
    rintro rfl
    have f : G.edist c z.val = ↑(r+1 : ℕ) := (mem_filter.mp hz).2
    rw [f,ENat.natCast_le_natCast,ENat.natCast_le_natCast] at d
    omega
  let X := T.filter fun z => z.val.2 = c.2
  refine ⟨X,?_,?_⟩
  · have cnt : X.card ≤ (univ : Finset Bool).card := by
      apply card_le_card_of_injOn (fun z : ↥S => decide (z.val.1.val < c.1.val))
      · exact fun _ _ => mem_univ _
      intro z hz v hv eq
      obtain ⟨a,b⟩ := mem_filter.mp hz
      obtain ⟨d,f⟩ := mem_filter.mp hv
      have h := coords z a
      have k := coords v d
      have iff : z.val.1.val < c.1.val ↔ v.val.1.val < c.1.val := by simpa using eq
      exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (b.trans f.symm))
    exact cnt.trans (by simpa using he)
  intro u v hu hv reach
  obtain ⟨z,hz,via⟩ := via_rim G S c (r+1) u v
    (hu.trans_lt (by exact_mod_cast Nat.lt_succ_self r))
    ((ENat.natCast_le_natCast.mpr (by omega)).trans hv) reach
  have side := coords z hz
  let m := (z.val.1,c.2)
  have dist : G.edist c m = ↑(r+1 : ℕ) := by
    have le : G.edist c m ≤ ↑(r+1 : ℕ) :=
      nearby (by omega) (by simp only [m]; omega) (by simp only [m]; omega) (.inl rfl)
    obtain ⟨k,eq,small⟩ := ENat.le_natCast_iff.mp le
    obtain ⟨a,b,_⟩ := movement eq.le
    simp only [m] at a b
    rw [eq,show k = r+1 by omega]
  let h : ↥S := ⟨m,in_ball.mpr (dist.le.trans (ENat.natCast_le_natCast.mpr (by omega)))⟩
  refine ⟨h,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_attach _ _,dist⟩,rfl⟩,?_⟩
  apply le_antisymm _ (SimpleGraph.edist_triangle (v := h))
  apply le_trans _ via.le
  apply add_le_add
  · rw [SimpleGraph.edist_comm,SimpleGraph.edist_comm (u := u) (v := z)]
    exact twin z h u rfl (distinct z hz u (.inl hu))
  exact twin z h v rfl (distinct z hz v (.inr hv))
end Better.Balls.Strip
