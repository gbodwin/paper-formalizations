import PartialEFT.Cone

namespace PartialEFT.Suzuki
open Finset Incidence
variable {L R E K : Type} [Field K] {T : Twist K} {I : Incidence L R E}

/-- An embedding of one point cone in a larger incidence structure.
The two closure conditions forbid additional incidences at the apex
or on a generator. There is no condition on the other point stars. -/
structure Chart (I : Incidence L R E) (T : Twist K) where
  left : Direction K ↪ L
  right : ConePoint K ↪ R
  span : ∀ d p, T.On d p ↔ ∃ e, I.point e = left d ∧ I.line e = right p
  atApex : ∀ e, I.line e = right none → ∃ d, I.point e = left d
  onGenerator : ∀ d e, I.point e = left d → ∃ p, I.line e = right p

/-- The actual local incidence construction satisfies the embedding conditions. -/
def standard (T : Twist K) : Chart (cone K) T where
  left := Function.Embedding.refl _
  right := Function.Embedding.refl _
  span := T.incident
  atApex e _ := ⟨e.1,rfl⟩
  onGenerator _ e _ := ⟨(cone K).line e,rfl⟩

section
variable [Fintype E] [Fintype K] [DecidableEq L] [DecidableEq R]

theorem fiber_count {D : Type} [Fintype D]
    (f : E → L) (g : E → R) (x : L) (A : D → R)
    (uniq : ∀ e d, f e = f d → g e = g d → e=d)
    (inj : Function.Injective A)
    (surj : ∀ e, f e = x → ∃ d, g e = A d)
    (hit : ∀ d, ∃ e, f e = x ∧ g e = A d) :
    (univ.filter fun e => f e = x).card = Fintype.card D := by
  let S := univ.filter fun e => f e = x
  have eq : S.image g = univ.image A := by
    ext r
    simp only [mem_image,S,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨e,m,rfl⟩
      obtain ⟨d,h⟩ := surj e m
      exact ⟨d,h.symm⟩
    · rintro ⟨d,rfl⟩
      exact hit d
  have u : Set.InjOn g S := by
    intro e he d hd z
    exact uniq e d ((mem_filter.mp he).2.trans (mem_filter.mp hd).2.symm) z
  exact (card_image_of_injOn u).symm.trans
    ((congrArg Finset.card eq).trans ((card_image_of_injective _ inj).trans card_univ))

theorem Chart.apex_degree (c : Chart I T) :
    (univ.filter fun e => I.line e = c.right none).card = (Fintype.card K)^2+1 := by
  rw [← direction_count]
  exact fiber_count I.line I.point _ c.left (fun e d h g => I.unique e d g h)
    c.left.injective c.atApex (fun d => by
      obtain ⟨e,u,v⟩ := (c.span d none).mp (T.on_apex d)
      exact ⟨e,v,u⟩)

theorem Chart.generator_degree (c : Chart I T) (d : Direction K) :
    (univ.filter fun e => I.point e = c.left d).card = Fintype.card K+1 := by
  rw [← Fintype.card_option]
  refine fiber_count I.point I.line _ (c.right ∘ leaf d) I.unique
    (c.right.injective.comp (leaf_inj d)) ?_ ?_
  · intro e he
    obtain ⟨p,hp⟩ := c.onGenerator d e he
    obtain ⟨t,rfl⟩ := (T.line_iff d p).mp ((c.span d p).mpr ⟨e,he,hp⟩)
    exact ⟨t,hp⟩
  · intro t
    exact (c.span d _).mp ((T.line_iff _ _).mpr ⟨t,rfl⟩)

end

/-- An incidence automorphism, with transport on the edge labels. -/
structure Move (I : Incidence L R E) where
  left : L ≃ L
  right : R ≃ R
  edge : E ≃ E
  pt : ∀ e, I.point (edge e) = left (I.point e)
  ln : ∀ e, I.line (edge e) = right (I.line e)

def Move.transport (m : Move I) {x : L} (D : I.Layers x) : I.Layers (m.left x) where
  p z := D.p (m.left.symm z)
  r z := D.r (m.right.symm z)
  root z := (D.root _).trans m.left.symm_apply_eq
  even _ := D.even _
  odd _ := D.odd _
  pointBound _ := D.pointBound _
  lineBound _ := D.lineBound _
  step e := by
    obtain ⟨e,rfl⟩ := m.edge.surjective e
    simpa only [m.pt,m.ln,Equiv.symm_apply_apply] using D.step e
  parentP z := by
    obtain ⟨z,rfl⟩ := m.left.surjective z
    intro a b
    rw [Equiv.symm_apply_apply] at a b
    obtain ⟨e,⟨u,v⟩,uniq⟩ := D.parentP z a b
    refine ⟨m.edge e,by simp [m.pt,m.ln,u,v],?_⟩
    intro y hy
    obtain ⟨y,rfl⟩ := m.edge.surjective y
    exact congrArg m.edge (uniq y (by simpa [m.pt,m.ln] using hy))
  parentR z := by
    obtain ⟨z,rfl⟩ := m.right.surjective z
    obtain ⟨e,⟨u,v⟩,uniq⟩ := D.parentR z
    refine ⟨m.edge e,by simp [m.pt,m.ln,u,v],?_⟩
    intro y hy
    obtain ⟨y,rfl⟩ := m.edge.surjective y
    exact congrArg m.edge (uniq y (by simpa [m.pt,m.ln] using hy))

theorem invariant [Fintype E] [DecidableEq L] (f : E → L) (x : L)
    (a : E ≃ E) (b : L ≃ L) (h : ∀ e, f (a e) = b (f e)) :
    (univ.filter fun e => f e = b x).card = (univ.filter fun e => f e = x).card := by
  have eq : (univ.filter fun e => f e = x).map a.toEmbedding =
      univ.filter fun e => f e = b x := by
    ext e
    obtain ⟨e,rfl⟩ := a.surjective e
    simp [h]
  rw [← eq,card_map]

theorem extend [Fintype K] [Fintype E] [DecidableEq L] [DecidableEq R]
    (c : Chart I T) (D : I.Layers (c.left none))
    (left : ∀ x, ∃ m : Move I, m.left (c.left none) = x)
    (right : ∀ y, ∃ m : Move I, m.right (c.right none) = y) :
    I.LocalOrder (Fintype.card K) := by
  refine ⟨⟨c.left none⟩,?_,?_,?_⟩
  · intro x
    obtain ⟨m,rfl⟩ := left x
    exact (invariant _ _ _ _ m.pt).trans (c.generator_degree none)
  · intro y
    obtain ⟨m,rfl⟩ := right y
    exact (invariant _ _ _ _ m.ln).trans c.apex_degree
  · intro x
    obtain ⟨m,rfl⟩ := left x
    exact ⟨m.transport D⟩

end PartialEFT.Suzuki
