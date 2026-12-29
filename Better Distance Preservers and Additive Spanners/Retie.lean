import EventBound
namespace Better.Branch
open Finset
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {P : Arcs V}
    {S : Finset V} {d : ℕ} {π : Scheme G}

/-- Every undirected optimum can be retied without adding a single directed arc
or modifying any unrelated route. Retain the very same undirected edge set. -/
theorem retie (m : Minimum π P) (src : Sources P S) (hd : Diameter (arcs G) S d) :
    ∃ ρ : Scheme G, overlay ρ P = overlay π P ∧ directed ρ P ⊆ directed π P ∧
      (∀ p ∉ P, ρ p = π p) ∧ Irredundant G P (directed ρ P) ∧
      (events ρ P).card ≤ P.card * (S.card * (2*d+1)) ∧
      (events ρ P).card ≤ 3*(P.card*S.card*d) := by
  obtain ⟨ρ,sub,irr,fixed⟩ := thin_support π P
  have bound := exact_events src hd irr
  refine ⟨ρ,m.retain sub,sub,fixed,irr,bound,?_⟩
  by_cases z : d = 0
  · subst d
    simp [zero_events src hd irr]
  exact bound.trans ((Nat.mul_le_mul_left P.card (Nat.mul_le_mul_left S.card
    (show 2*d+1 ≤ 3*d by omega))).trans (by ring_nf;exact le_rfl))

theorem optimal_edges (m : Minimum π P) (src : Sources P S) (hd : Diameter (arcs G) S d) :
    ((overlay π P).ncard:ℝ) ≤ 3*((Fintype.card V:ℝ) +
      ((Fintype.card V:ℝ)*((P.card*S.card*d:ℕ):ℝ))^(1/2:ℝ)) := by
  classical
  obtain ⟨ρ,eq,_,_,_,_,bound⟩ := retie m src hd
  have sub : overlay ρ P ⊆ (fun e : V × V => s(e.1,e.2)) '' (directed ρ P : Set _) := by
    rintro _ ⟨p,hp,i,hi,rfl⟩
    exact ⟨(_, _),(mem ρ P).mpr ⟨p,hp,i,hi,rfl⟩,rfl⟩
  have c : (overlay ρ P).ncard ≤ (directed ρ P).card := by
    simpa using (Set.ncard_le_ncard sub).trans Set.ncard_image_le
  rw [← eq]
  apply (Nat.cast_le.mpr c).trans
  apply cluster_rate
  rw [count] at bound
  exact (collision_bound (directed ρ P) Prod.snd).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right bound _))

/-- For each unordered edge some demand must use it, with no orientation specified. -/
theorem Minimum.essential (m : Minimum π P) {H : SimpleGraph V} (eq : H.edgeSet = overlay π P)
    (le : H ≤ G) {e : Sym2 V} (use : e ∈ H.edgeSet) :
    ∃ p ∈ P, ∀ r : Route (arcs G) (arcs H) p,
      ∃ i < r.n, s(r.w.atV i,r.w.atV (i+1)) = e := by
  classical
  by_contra! avoid
  have sub : arcs H ⊆ arcs G := by
    rintro ⟨x,y⟩ h
    exact mem_arcs.mpr (le (mem_arcs.mp h))
  have ex (p : V × V) : ∃ r : Route (arcs G) (arcs G) p, p ∈ P →
      ∀ i < r.n, s(r.w.atV i,r.w.atV (i+1)) ∈ H.edgeSet ∧ s(r.w.atV i,r.w.atV (i+1)) ≠ e := by
    by_cases hp : p ∈ P
    · obtain ⟨r,a⟩ := avoid p hp
      exact ⟨⟨r.n,r.w.mono sub,r.sh⟩,fun _ i hi =>
        ⟨H.mem_edgeSet.mpr (mem_arcs.mp (r.w.step i hi)),a i hi⟩⟩
    exact ⟨π p,fun h => (hp h).elim⟩
  choose ρ h using ex
  have contained : overlay ρ P ⊆ H.edgeSet := by
    rintro _ ⟨p,hp,i,hi,rfl⟩
    exact (h p hp i hi).1
  have size := m ρ
  rw [← eq] at size
  have inc := Set.eq_of_subset_of_ncard_le contained size
  have he : e ∈ overlay ρ P := inc.symm ▸ use
  obtain ⟨p,hp,i,hi,s⟩ := he
  exact (h p hp i hi).2 s.symm
end Better.Branch
