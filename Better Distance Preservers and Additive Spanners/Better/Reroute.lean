import Better.Bottleneck

namespace Better.Balls
open Finset
variable {V : Type*} [Fintype V] {G H : SimpleGraph V} {x y : V} {n : ℕ}

noncomputable def missing (H : SimpleGraph V) (w : Walk (arcs G) x y n) : Finset ℕ := by
  classical
  exact (range n).filter (fun i => ¬H.Adj (w.atV i) (w.atV (i+1)))

theorem mem_missing {w : Walk (arcs G) x y n} {i : ℕ} :
    i ∈ missing H w ↔ i < n ∧ ¬H.Adj (w.atV i) (w.atV (i+1)) := by
  classical simp [missing]

theorem walk_of_edist {m : ℕ} (h : G.edist x y = m) : Nonempty (Walk (arcs G) x y m) := by
  obtain ⟨u,hu⟩ := SimpleGraph.exists_walk_of_edist_eq_coe h
  subst m
  exact ⟨⟨u.getVert,u.getVert_zero,u.getVert_length,fun i hi => mem_arcs.mpr (u.adj_getVert_succ hi)⟩⟩

theorem least_missing (H : SimpleGraph V) (h : G.edist x y = n) :
    ∃ w : Walk (arcs G) x y n, ∀ v : Walk (arcs G) x y n,
      (missing H w).card ≤ (missing H v).card := by
  classical
  obtain ⟨u⟩ := walk_of_edist h
  have ex : ∃ c, ∃ v : Walk (arcs G) x y n, (missing H v).card = c := ⟨_,u,rfl⟩
  obtain ⟨w,hw⟩ := Nat.find_spec ex
  exact ⟨w,fun v => hw.le.trans (Nat.find_min' ex ⟨v,rfl⟩)⟩

theorem segment_distance (h : G.edist x y = n) (w : Walk (arcs G) x y n)
    {a b : ℕ} (ab : a ≤ b) (bn : b ≤ n) :
    G.edist (w.atV a) (w.atV b) = ↑(b-a) := by
  have le := walk_bound (H := G) (fun _ _ e => mem_arcs.mp e) (w.portion a b ab bn)
  obtain ⟨m,eq,hm⟩ := ENat.le_natCast_iff.mp le
  obtain ⟨v⟩ := walk_of_edist eq
  have sh : Short (arcs G) x y n := by
    intro k z
    have h' := walk_bound (H := G) (fun _ _ e => mem_arcs.mp e) z
    rw [h] at h'
    exact ENat.natCast_le_natCast.mp h'
  have lb := w.gap (Subset.refl _) sh (ab.trans bn) bn v
  rw [eq,show m = b-a by omega]

/-- On a minimum-loss geodesic every interval replaceable within H
already contains only H-edges, regardless of how many clusters overlap. -/
theorem no_missing (sub : H ≤ G) (h : G.edist x y = n) (w : Walk (arcs G) x y n)
    (opt : ∀ v : Walk (arcs G) x y n, (missing H w).card ≤ (missing H v).card)
    {a b : ℕ} (ab : a ≤ b) (bn : b ≤ n)
    (short : H.edist (w.atV a) (w.atV b) ≤ ↑(b-a))
    {i : ℕ} (ai : a ≤ i) (ib : i < b) : H.Adj (w.atV i) (w.atV (i+1)) := by
  classical
  have ge := SimpleGraph.edist_anti (u := w.atV a) (v := w.atV b) sub
  rw [segment_distance h w ab bn] at ge
  obtain ⟨u⟩ := walk_of_edist (le_antisymm short ge)
  let f := fun k => if a ≤ k ∧ k ≤ b then u.atV (k-a) else w.atV k
  have fa : f a = w.atV a := by simp [f,ab,u.first]
  have fb : f b = w.atV b := by simp [f,ab,u.last]
  have inside (k) (ha : a ≤ k) (hb : k < b) : H.Adj (f k) (f (k+1)) := by
    simp only [f,ite_eq_left (show a ≤ k ∧ k ≤ b by omega),
      ite_eq_left (show a ≤ k+1 ∧ k+1 ≤ b by omega)]
    rw [show k+1-a = k-a+1 by omega]
    exact mem_arcs.mp (u.step _ (by omega))
  have outside (k) (hk : k < n) (nc : ¬(a ≤ k ∧ k < b)) :
      f k = w.atV k ∧ f (k+1) = w.atV (k+1) := by
    have o (j : ℕ) (hj : j ≤ a ∨ b ≤ j) : f j = w.atV j := by
      by_cases l : j = a
      · exact l.symm ▸ fa
      by_cases r : j = b
      · exact r.symm ▸ fb
      exact ite_eq_right (by omega : ¬ (a ≤ j ∧ j ≤ b))
    exact ⟨o _ (by omega),o _ (by omega)⟩
  have f0 : f 0 = x := by
    by_cases z : a = 0
    · exact (show f 0 = w.atV 0 by simpa only [z] using fa).trans w.first
    exact (ite_eq_right (show ¬ (a ≤ 0 ∧ 0 ≤ b) by omega)).trans w.first
  have fn : f n = y := by
    by_cases z : b = n
    · exact (show f n = w.atV n by simpa only [z] using fb).trans w.last
    exact (ite_eq_right (show ¬ (a ≤ n ∧ n ≤ b) by omega)).trans w.last
  have step (k) (hk : k < n) : (f k,f (k+1)) ∈ arcs G := by
    by_cases c : a ≤ k ∧ k < b
    · exact mem_arcs.mpr (sub (inside k c.1 c.2))
    obtain ⟨l,r⟩ := outside k hk c
    rw [l,r]
    exact w.step _ hk
  let v : Walk (arcs G) x y n := ⟨f,f0,fn,step⟩
  have ss : missing H v ⊆ missing H w := by
    intro k hk
    obtain ⟨lt,nh⟩ := mem_missing.mp hk
    have c : ¬(a ≤ k ∧ k < b) := fun z => nh (inside k z.1 z.2)
    obtain ⟨l,r⟩ := outside k lt c
    exact mem_missing.mpr ⟨lt,by rw [← l,← r]; exact nh⟩
  by_contra bad
  have proper : missing H v ⊂ missing H w :=
    (ssubset_iff_of_subset ss).mpr ⟨i,mem_missing.mpr ⟨by omega,bad⟩,
      fun hi => (mem_missing.mp hi).2 (inside i ai ib)⟩
  exact (card_lt_card proper).not_ge (opt v)

end Better.Balls
