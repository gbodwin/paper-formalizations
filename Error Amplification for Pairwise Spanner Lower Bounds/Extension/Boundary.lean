import Extension.Exact
open SimpleGraph Finset Amplification
open scoped Classical
namespace Extension
noncomputable section
variable {V : Type} {P : Finset (V × V)} {G : SimpleGraph V}

/-- Match the overview's literal single-edge-deletion condition. -/
theorem deletion_iff : Essential G P ↔
    ∀ e ∈ G.edgeSet, ¬Spans G (G.deleteEdges {e}) P 0 := by
  constructor
  · intro h e he hs
    obtain ⟨p,hp,req⟩ := h e he
    have hh : (G.deleteEdges {e}).edist p.1 p.2 ≤ G.edist p.1 p.2 := by
      simpa using hs.2 p hp
    have eq := le_antisymm hh (edist_anti hs.1)
    have hr := edist_ne_top_iff_reachable.mp
      (ne_top_of_le_ne_top (edist_ne_top_iff_reachable.mpr req.1) hh)
    obtain ⟨w,hw⟩ := hr.exists_walk_length_eq_edist
    have mem := req.2 (w.mapLe hs.1) (by
      rw [Walk.length_mapLe]
      exact ENat.natCast_inj.mp (hw.trans (eq.trans req.1.coe_dist_eq_edist.symm)))
    rw [mapLe_edges] at mem
    have gone := w.edges_subset_edgeSet mem
    rw [edgeSet_deleteEdges] at gone
    exact gone.2 rfl
  · intro h e he
    by_contra! missing
    exact h e he ⟨deleteEdges_le _,fun p hp => by simpa using bypass (missing p hp)⟩

/-- A whole family of edge-essential inputs on which the three preprocessing
properties cannot all hold with comparable sizes. Every output demand would
need a distinct edge as soon as a positive fraction has been assigned. -/
theorem sparse_obstruction (C D : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (P : Finset (Fin n × Fin n)),
      Essential G P ∧ G.edgeFinset.card = 1 ∧
      (∀ (E Q : Type) (_ : Fintype E) (_ : Fintype Q),
        Fintype.card E ≤ C*G.edgeFinset.card → P.card ≤ D*Fintype.card Q →
        ¬Nonempty (Q ↪ E)) := by
  let n := D*C+2
  let x : Fin n := ⟨0,by unfold n; omega⟩
  let y : Fin n := ⟨1,by unfold n; omega⟩
  have ne : x ≠ y := fun h => (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val h)
  let G := edge x y
  let P : Finset (Fin n × Fin n) := univ
  have eg : G.edgeSet = {s(x,y)} := edgeSet_edge_of_ne ne
  have single (A : SimpleGraph (Fin n)) (h : A.edgeSet = {s(x,y)}) : A.edgeFinset.card = 1 := by
    have e : A.edgeFinset = {s(x,y)} := by rw [← coe_inj,coe_edgeFinset,h,coe_singleton]
    rw [e,card_singleton]
  have one := single G eg
  refine ⟨n,G,P,?_,one,?_⟩
  · intro e he
    rw [eg] at he
    obtain rfl : e = s(x,y) := he
    exact ⟨(x,y),mem_univ _,adjacent_requires (show G.Adj x y from
      (show s(x,y) ∈ G.edgeSet by rw [eg]; exact rfl))⟩
  intro E Q instE instQ hE hQ inj
  obtain ⟨f⟩ := inj
  rw [one,mul_one] at hE
  have q := hQ.trans (Nat.mul_le_mul_left D ((Fintype.card_le_of_injective f f.injective).trans hE))
  simp only [P,card_univ,Fintype.card_prod,Fintype.card_fin] at q
  have a : n ≤ n*n := Nat.le_mul_of_pos_left _ (by unfold n; omega)
  unfold n at *
  omega

/-- D at least the order makes all threshold demands vacuous. -/
theorem vacuous [Fintype V] {D b : ℕ} (h : Fintype.card V ≤ D) :
    Threshold.LongSpans G ⊥ D b := by
  refine ⟨bot_le,?_⟩
  intro x y far
  by_cases r : G.Reachable x y
  · obtain ⟨w,hw⟩ := r.exists_walk_length_eq_dist
    have lt := (w.isPath_of_length_eq_dist hw).length_lt.trans_le h
    rw [← r.coe_dist_eq_edist,← hw,ENat.natCast_le_natCast] at far
    omega
  · rw [edist_eq_top_of_not_reachable r,top_add]; exact le_top

/-- A singleton subset cannot have a positive lower bound. -/
theorem singleton [Fintype V] (x : V) :
    Spans G ⊥ (({x} : Finset V) ×ˢ {x}) 0 ∧ (⊥ : SimpleGraph V).edgeFinset.card = 0 := by
  simp [Spans]

/-- A signed negative allowance (the printed k=0) fails even on one edge. -/
theorem negative {x y : V} (h : G.Adj x y) (H : SimpleGraph V) (sub : H ≤ G) :
    ¬H.edist x y + 1 ≤ G.edist x y := by
  have lo : G.edist x y ≤ H.edist x y := edist_anti sub
  rw [edist_eq_one_iff_adj.mpr h] at lo ⊢
  intro e
  have absurd := (add_le_add_left lo 1).trans e
  exact (by decide : ¬(1:ℕ) + 1 ≤ 1) (by exact_mod_cast absurd)
end
end Extension
