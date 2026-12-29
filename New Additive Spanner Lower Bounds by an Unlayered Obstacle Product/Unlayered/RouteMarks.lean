import Unlayered.Incident
namespace Unlayered.Product.Config
open Grid SimpleGraph Finset Moves
open scoped Classical
noncomputable section
variable (C : Config) {u v : C.Node} {a : C.Demand} {i j : ℕ}

theorem marked_local (hj : j ≤ len C.hi (C.label a)) (h : C.Mark (C.localPoint a i j)) :
    C.localPoint a i j = C.port a i := by
  have hh := (C.mark_inside h).1
  have hu := (C.hi.shape _ (C.label a).2.property).1
  have hx := (coords C.hi (C.label a) hj).1
  have hl : 1 ≤ x (C.label a).1.val := by unfold x;omega
  have hv := (C.label a).1.property.1
  have he : j = 0 := by
    by_contra hn
    have h₁ : (1 : ℤ) ≤ j := by omega
    have h₂ : 0 ≤ (C.label a).2.val.1 := by omega
    change 2*x (point C.hi (C.label a) j) ≤ C.ri at hh
    linarith only [hl,hu,hh,hx,mul_le_mul_of_nonneg_right h₁ h₂]
  rw [he,localPoint,first_point]
  rfl

theorem marked_edge (h : C.Mark u) (he : s(u,v) ∈ C.route a) :
    ∃ i ≤ len C.ho a, u = C.port a i := by
  obtain ⟨i,hi,hp⟩ := mem_biUnion.mp he
  have hi' := mem_range.mp hi
  rcases mem_union.mp hp with hb|hc
  · obtain ⟨j,hj,hf⟩ := mem_image.mp hb
    have hj' := mem_range.mp hj
    refine ⟨i,hi'.le,?_⟩
    rcases Sym2.eq_iff.mp hf with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact C.marked_local hj'.le h
    · exact C.marked_local hj' h
  · rcases C.end_of_link hc (C.mark_core h) with rfl|rfl
    · have hf : C.localPoint a i (len C.hi (C.label a)) = C.stop a i :=
        congrArg (C.inside (C.loc a i)) (last_point C.hi (C.label a))
      rw [← hf] at h ⊢
      exact ⟨i,hi'.le,C.marked_local le_rfl h⟩
    · exact ⟨_,hi',rfl⟩

theorem marked_start (p : C.product.Walk u v) (hm : C.Mark u) (hl : 0 < p.length)
    (he : ∀ e ∈ p.edges, e ∈ C.route a) : ∃ i ≤ len C.ho a, u = C.port a i := by
  cases p with
  | nil => simp at hl
  | cons e q => exact C.marked_edge hm (he _ (by rw [Walk.edges_cons];exact List.mem_cons_self))

theorem not_stationary (p : C.product.Walk u v) (h : IsMove C.Mark p) (hp : p.IsPath)
    (he : ∀ e ∈ p.edges, e ∈ C.route a) : ¬ C.Internal u v p.edges := by
  intro hh
  obtain ⟨i,hi,rfl⟩ := C.marked_start p h.1 h.2.2.1 he
  obtain ⟨j,hj,rfl⟩ := C.marked_start (a := a) p.reverse h.2.1 (by simpa using h.2.2.1)
    (by simpa using he)
  obtain ⟨o,hu,hv,_⟩ := hh
  have heq := (C.copy_unique hu (C.in_copy (C.loc a i) (C.input a))).symm.trans
    (C.copy_unique hv (C.in_copy (C.loc a j) (C.input a)))
  obtain ⟨_,rfl⟩ := C.vertex_unique hi hj heq rfl
  exact h.2.2.1.ne' (Walk.length_eq_zero_iff.mpr (Walk.isPath_iff_nil.mp hp))

end
end Unlayered.Product.Config
