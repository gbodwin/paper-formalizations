import Directed.Edge

namespace Directed.Edge
open Finset
variable {V E P K : Type} [Fintype V] [Fintype E]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Each edge has one port at its tail. The graph admits both direct
port-to-port steps and steps through an original vertex. -/
structure Ports (g : Graph V E) (P : Type) where
  label : E → P
  loc : P → V
  src : ∀ e, loc (label e) = g.src e

namespace Ports
variable {g : Graph V E} (p : Ports g P)
def port (e : E) : V ⊕ P := .inr (p.label e)
def atNode : V ⊕ P → V := Sum.elim id p.loc

def arc : V ⊕ P → V ⊕ P → Prop
  | .inl a, q => a = p.atNode q ∧ ∃ y, q = .inr y
  | .inr j, q => ∃ e, p.label e = j ∧ g.dst e = p.atNode q

omit [Fintype V] [Fintype E] in
theorem located (e : E) : p.atNode (p.port e) = g.src e := p.src e

variable {S : Finset E} {T : Finset (V ⊕ P)} {a b : V}

omit [Fintype E] in
theorem lift (h : Walk g S a b) (hs : ∀ e ∈ S, p.port e ∈ T) (hne : a ≠ b) :
    Can p.arc T (.inl a) (.inl b) := by
  suffices ∃ e ∈ S, g.src e = a ∧ Can p.arc T (p.port e) (.inl b) by
    obtain ⟨e,he,ha,hc⟩ := this
    exact .step (v := p.port e) ⟨ha.symm.trans (p.located e).symm,_,rfl⟩ (hs e he) hc
  unfold Walk at h
  induction h with
  | refl => contradiction
  | edge e =>
    obtain ⟨x,hx,ha,hb⟩ := e
    exact ⟨x,hx,ha,.edge ⟨x,rfl,hb⟩⟩
  | @step a v b e _ _ ih =>
    obtain ⟨x,hx,ha,hv⟩ := e
    refine ⟨x,hx,ha,?_⟩
    by_cases eq : v = b
    · exact .edge ⟨x,rfl,hv.trans eq⟩
    obtain ⟨y,hy,hy',hc⟩ := ih eq
    exact .step (v := p.port y) ⟨x,rfl,hv.trans (hy'.symm.trans (p.located y).symm)⟩
      (hs y hy) hc

def selected [DecidableEq (V ⊕ P)] (T : Finset (V ⊕ P)) : Finset E :=
  univ.filter fun e => p.port e ∈ T

variable [DecidableEq (V ⊕ P)]

theorem project {u v : V ⊕ P} (h : Can p.arc T u v)
    (h0 : ∀ j, u = .inr j → u ∈ T) :
    Walk g (p.selected T) (p.atNode u) (p.atNode v) := by
  have step : ∀ x y, p.arc x y → (∀ j, x = .inr j → x ∈ T) →
      Walk g (p.selected T) (p.atNode x) (p.atNode y) := by
    rintro (a|j) y e hx
    · change a = p.atNode y ∧ _ at e
      change Walk _ _ a _
      rw [e.1]
      exact Can.refl _
    · obtain ⟨i,hi,he⟩ := e
      subst j
      exact Can.edge ⟨i,mem_filter.mpr ⟨mem_univ _,hx _ rfl⟩,(p.src i).symm,he⟩
  induction h with
  | refl => exact Can.refl _
  | edge e => exact step _ _ e h0
  | step e hx _ ih =>
    exact Can.join (step _ _ e h0) (mem_univ _) (ih fun _ _ => hx)

omit [Fintype V] [Fintype E] [DecidableEq (V ⊕ P)] in
theorem inj {T : Finset E} (h : Set.InjOn g.src ↑T) : Set.InjOn p.port ↑T := by
  intro i hi j hj he
  exact h hi hj ((p.located i).symm.trans ((congrArg p.atNode he).trans (p.located j)))

/-- Lower and upper estimates refer to thresholded weights on the ports. -/
theorem far {w : E → K} {d : V ⊕ P → K} {δ : K}
    (hd : ∀ j, 0 ≤ d j) (hδ : (Fintype.card V : K)*δ ≤ 1) (h0 : 0 ≤ δ)
    (hl : ∀ e, 2 * w e ≤ d (p.port e) + δ)
    (hf : Far g w a b) : Directed.Far p.arc d (.inl a) (.inl b) := by
  intro U h
  have hp : Walk g (p.selected U) a b := p.project h (by simp)
  obtain ⟨T,hT,ht,hin,hsize⟩ := shrink hp
  have hsub : T.image p.port ⊆ U := by
    intro y hy
    obtain ⟨e,he,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp (hT he)).2
  have hsum := sum_le_sum_of_subset_of_nonneg (f := d) hsub (fun x _ _ => hd x)
  rw [sum_image (p.inj hin)] at hsum
  have h1 := sum_le_sum (s := T) (fun e _ => hl e)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at h1
  have hh := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsize) h0).trans hδ
  linarith [hf T ht]

theorem pull {w : E → K} {d : V ⊕ P → K} {δ : K}
    (hd : ∀ j, 0 ≤ d j) (hδ : (Fintype.card V : K)*δ ≤ 1) (h0 : 0 ≤ δ)
    (hl : ∀ e, 2 * w e ≤ d (p.port e) + δ)
    (hx : Directed.Cuts p.arc d T) : Cuts g w (p.selected T) := by
  intro a b hf S hs
  have ne : a ≠ b := by
    rintro rfl
    exact one_pos.not_ge (by simpa only [sum_empty] using hf ∅ (Can.refl a) : (1:K) ≤ 0)
  obtain ⟨j,hj,hj'⟩ := hx _ _ (p.far hd hδ h0 hl hf) (S.image p.port)
    (p.lift hs (fun e he => mem_image_of_mem _ he) ne)
  obtain ⟨e,he,rfl⟩ := mem_image.mp hj
  exact ⟨e,he,mem_filter.mpr ⟨mem_univ _,hj'⟩⟩
end Ports
end Directed.Edge
