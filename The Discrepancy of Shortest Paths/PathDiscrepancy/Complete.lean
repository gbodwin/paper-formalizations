import PathDiscrepancy.Connected

/-! Complete the base graph by adding expensive edges only between distinct
levels. This step is for the bipartite and privacy constructions only.
It has no implication for planarity. -/
namespace PathDiscrepancy.Ordered
open Finset
variable {V R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {a b : V → V → Prop} {w : V → V → R}

noncomputable def surcharge (a : V → V → Prop) (w : V → V → R) (M : R) (x y : V) : R := by
  classical
  exact if a x y then w x y else M

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem old_cost {M : R} {p : List V} (h : p.IsChain a) :
    cost (surcharge a w M) p = cost w p := by
  classical
  induction p using List.twoStepInduction with
  | nil => rfl
  | singleton => rfl
  | cons_cons x y t _ ih =>
    obtain ⟨xy,tail⟩ := List.isChain_cons_cons.mp h
    rw [cost,ih y tail]
    simp only [surcharge,xy,↓reduceIte]
    rfl

theorem expensive (pos : ∀ x y, a x y → 0 < w x y) (M : R) (hm : 0 < M)
    (p : List V) : 0 ≤ cost (surcharge a w M) p ∧
      (p.IsChain a ∨ M ≤ cost (surcharge a w M) p) := by
  classical
  induction p using List.twoStepInduction with
  | nil => exact ⟨le_rfl,.inl .nil⟩
  | singleton => exact ⟨le_rfl,.inl (.singleton _)⟩
  | cons_cons x y t _ ih =>
    obtain ⟨nn,more⟩ := ih y
    rw [cost]
    by_cases xy : a x y
    · rw [show surcharge a w M x y = w x y by simp [surcharge,xy]]
      refine ⟨add_nonneg (pos _ _ xy).le nn,?_⟩
      rcases more with h|h
      · exact .inl (List.isChain_cons_cons.mpr ⟨xy,h⟩)
      · exact .inr (h.trans (le_add_of_nonneg_left (pos _ _ xy).le))
    · rw [show surcharge a w M x y = M by simp [surcharge,xy]]
      exact ⟨add_nonneg hm.le nn,.inr (le_add_of_nonneg_right nn)⟩

variable [DecidableEq V] [Fintype V]

theorem completion (pos : ∀ x y, a x y → 0 < w x y) (sym : ∀ x y, w x y = w y x)
    (und : ∀ x y, a x y ↔ a y x) (sub : ∀ x y, a x y → b x y) :
    ∃ d : V → V → R, (∀ x y, 0 < d x y) ∧ (∀ x y, d x y = d y x) ∧
      ∀ x y p, uniqueSimple a w x y p → uniqueSimple b d x y p := by
  classical
  obtain ⟨M,hm,large⟩ := above_all (words V (Fintype.card V)) (cost w)
  refine ⟨surcharge a w M,?_,?_,?_⟩
  · intro x y
    by_cases h : a x y
    · simpa [surcharge,h] using pos x y h
    · simpa [surcharge,h] using hm
  · intro x y
    simp only [surcharge,und x y,sym x y]
  · intro x y p hp
    refine ⟨⟨hp.1.1,hp.1.2.1,hp.1.2.2.imp (fun {u v} e => sub u v e)⟩,hp.2.1,?_⟩
    intro q hq nq ne
    rw [old_cost hp.1.2.2]
    rcases (expensive pos M hm q).2 with chain|high
    · rw [old_cost chain]
      exact hp.2.2 q ⟨hq.1,hq.2.1,chain⟩ nq ne
    exact (large p (words_mem _ _ (length_bound hp.2.1))).trans_le high

variable {l : V → ℕ} {G : Finset (V × V)}

omit [DecidableEq V] in
theorem levels_edge {x y : V} (h : l x ≠ l y) : baseAdj univ l x y := by
  rcases lt_or_gt_of_ne h with lt|gt
  · exact .inl ⟨mem_univ _,lt⟩
  · exact .inr ⟨mem_univ _,gt⟩

omit [DecidableEq V] in
theorem levels_connected (varies : ∃ u v, l u ≠ l v) (x y : V) : Reach (baseAdj univ l) x y := by
  by_cases ne : l x ≠ l y
  · exact (Reach.refl _ y).pre (levels_edge ne)
  push Not at ne
  obtain ⟨u,v,uv⟩ := varies
  have alt : ∃ z, l x ≠ l z := by
    by_cases eq : l x = l u
    · exact ⟨v,eq.symm ▸ uv⟩
    · exact ⟨u,eq⟩
  obtain ⟨z,hz⟩ := alt
  have zy : l z ≠ l y := fun e => hz (ne.trans e.symm)
  exact ((Reach.refl _ y).pre (levels_edge zy)).pre (levels_edge hz)

theorem full_levels (pos : ∀ x y, baseAdj G l x y → 0 < w x y)
    (sym : ∀ x y, w x y = w y x) :
    ∃ d : V → V → R, (∀ x y, 0 < d x y) ∧ (∀ x y, d x y = d y x) ∧
      ∀ x y p, uniqueSimple (baseAdj G l) w x y p → uniqueSimple (baseAdj univ l) d x y p := by
  apply completion pos sym
  · intro x y
    exact or_comm
  intro x y h
  rcases h with h|h
  · exact .inl ⟨mem_univ _,h.2⟩
  · exact .inr ⟨mem_univ _,h.2⟩

end PathDiscrepancy.Ordered
