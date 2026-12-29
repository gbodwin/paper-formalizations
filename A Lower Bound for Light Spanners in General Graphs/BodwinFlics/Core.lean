import BodwinFlics.Bipartition
/-! §2.1. Delete low-degree vertices before splitting. Counting the
deletions against the original vertex set keeps the entire edge budget. -/
namespace BodwinFlics
open SimpleGraph VFTSpanners Finset
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V]

theorem retained_core (G : SimpleGraph V) (a : ℕ) :
    ∃ U : Finset V,
      G.edgeFinset.card ≤ (G.induce (↑U : Set V)).edgeFinset.card + a*Fintype.card V ∧
      ∀ v : {x // x ∈ U}, a ≤ (G.induce (↑U : Set V)).degree v := by
  let C := (univ : Finset (Finset V)).filter (fun U : Finset V => G.edgeFinset.card + a*U.card ≤
    (G.induce (↑U : Set V)).edgeFinset.card + a*Fintype.card V)
  have hfull : (univ : Finset V) ∈ C := by
    let e : (↑(univ : Finset V) : Set V) ≃ V :=
      { toFun := Subtype.val
        invFun := fun v => ⟨v, mem_univ v⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let i : G.induce (↑(univ : Finset V) : Set V) ≃g G :=
      RelIso.mk e (by intro x y; rfl)
    apply mem_filter.mpr
    exact ⟨mem_univ _,by rw [card_univ, i.card_edgeFinset_eq]⟩
  obtain ⟨U,hU,hmin⟩ := exists_min_image C Finset.card ⟨_,hfull⟩
  have hd := (mem_filter.mp hU).2
  refine ⟨U,(Nat.le_add_right _ _).trans hd,fun v => ?_⟩
  by_contra! hlow
  have he := induced_erase_edge_count G U v
  have hc := card_erase_of_mem v.2
  have hpos : 1 ≤ U.card := one_le_card.mpr ⟨v,v.2⟩
  have hmul : a*(U.erase v.1).card + a = a*U.card := by
    rw [hc]
    have heq := congrArg (fun x => a*x) (Nat.sub_add_cancel hpos)
    simpa only [Nat.mul_add, Nat.mul_one] using heq
  have hdel : U.erase v.1 ∈ C := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rw [he]
    omega
  have hsmall := hmin (U.erase v.1) hdel
  omega

theorem attaining_girth (n r : ℕ) :
    ∃ G : SimpleGraph (Fin n), HighGirth G (2*r) ∧
      extremalEdges n (2*r) ≤ G.edgeFinset.card := by
  let S := (univ : Finset (SimpleGraph (Fin n))).filter (fun G => HighGirth G (2*r))
  have hS : S.Nonempty := by
    refine ⟨⊥,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    intro v p hp
    cases p with
    | nil => exact (hp.ne_nil rfl).elim
    | cons h p => exact h.elim
  obtain ⟨G,hG,hmax⟩ := exists_max_image S (fun G => G.edgeFinset.card) hS
  exact ⟨G,(mem_filter.mp hG).2,Finset.sup_le hmax⟩

end BodwinFlics
