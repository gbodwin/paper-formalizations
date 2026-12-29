import Directed.Dyadic
namespace Directed.Edge
open Finset

variable {V E K : Type} [Fintype V] [Fintype E] [LinearOrder V] [DecidableEq E]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {g : Graph V E} {D : Finset (V × V)} {S X : Finset E} {c w : E → K}

instance viaDec (g : Graph V E) (S : Finset E) : DecidableRel (via g S) := by
  intro x y
  unfold via
  infer_instance

instance walkDec (g : Graph V E) (S : Finset E) (a b : V) : Decidable (Walk g S a b) := by
  unfold Walk
  infer_instance

instance farDec (g : Graph V E) (w : E → K) (a b : V) : Decidable (Far g w a b) := by
  unfold Far
  infer_instance

def rows (g : Graph V E) (D : Finset (V × V)) : Finset (Finset E) :=
  univ.filter (fun S => ∃ p ∈ D, Walk g S p.1 p.2)

omit [DecidableEq E] in
theorem mem_rows : S ∈ rows g D ↔ ∃ p ∈ D, Walk g S p.1 p.2 := by simp [rows]

omit [DecidableEq E] in
theorem invalid : ∅ ∈ rows g D ↔ ∃ a, (a,a) ∈ D := by
  rw [mem_rows]
  constructor
  · rintro ⟨⟨a,b⟩,hp,h⟩
    change Can (via g ∅) univ a b at h
    cases h with
    | refl => exact ⟨_,hp⟩
    | edge e => simp [via] at e
    | step e _ _ => simp [via] at e
  · rintro ⟨a,ha⟩
    exact ⟨(a,a),ha,Can.refl a⟩

omit [IsStrictOrderedRing K] [DecidableEq E] in
theorem covers_iff : Covers (rows g D) w ↔ ∀ p ∈ D, Far g w p.1 p.2 := by
  constructor
  · exact fun h p hp S hs => h S (mem_rows.mpr ⟨p,hp,hs⟩)
  · intro h S hs
    obtain ⟨p,hp,hcan⟩ := mem_rows.mp hs
    exact h p hp S hcan

omit [IsStrictOrderedRing K] [DecidableEq E] in
theorem hit_of_cut (hd : ∀ p ∈ D, Far g w p.1 p.2) (hx : Cuts g w X) :
    Hits (rows g D) X := by
  intro T ht
  obtain ⟨p,hp,h⟩ := mem_rows.mp ht
  exact hx _ _ (hd p hp) T h

/-- A minimal allowed edge set carries a simple path, with a unique edge
available at each traversed tail. No proper subset still supports the demand. -/
def Route (g : Graph V E) (a b : V) (S : Finset E) :=
  (∃ l, Simple (via g S) a b l) ∧ Set.InjOn g.src ↑S ∧
    ∀ T ⊆ S, Walk g T a b → T = S

omit [Fintype E] [LinearOrder V] [DecidableEq E] in
theorem minimal {a b : V} (h : Walk g S a b) : ∃ T ⊆ S, Route g a b T := by
  classical
  obtain ⟨T,ht,hm⟩ := exists_min_image
    (S.powerset.filter (fun T => Walk g T a b)) Finset.card
    ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),h⟩⟩
  obtain ⟨hs,hc⟩ := mem_filter.mp ht
  have sub := mem_powerset.mp hs
  have hmin : ∀ U ⊆ T, Walk g U a b → U = T := by
    intro U hu he
    exact eq_of_subset_of_card_le hu (hm _ (mem_filter.mpr ⟨mem_powerset.mpr (hu.trans sub),he⟩))
  obtain ⟨U,hu,he,hin,_⟩ := shrink hc
  obtain ⟨l,hl,_⟩ := Can.simple hc
  exact ⟨T,sub,⟨l,hl⟩,hmin U hu he ▸ hin,hmin⟩

structure Family (g : Graph V E) (D : Finset (V × V)) (I : Type) where
  pair : I → V × V
  path : I → Finset E
  demand : ∀ i, pair i ∈ D
  route : ∀ i, Route g (pair i).1 (pair i).2 (path i)

def Family.Routed {I : Type} [Fintype I] (r : Family g D I) (c : E → K) (f : I → K) :=
  (∀ i, 0 ≤ f i) ∧ ∀ e, ∑ i, (if e ∈ r.path i then f i else 0) ≤ c e

omit [LinearOrder V] in
theorem weak_path {I : Type} [Fintype I] {r : Family g D I} {f : I → K}
    (hr : r.Routed c f) (hw : ∀ x, 0 ≤ w x) (hd : ∀ p ∈ D, Far g w p.1 p.2) :
    ∑ i, f i ≤ bill c w := by
  let A : E → I → K := fun x i => if x ∈ r.path i then 1 else 0
  have hp : LP.Primal A c f := by
    simpa only [LP.Primal,Family.Routed,A,ite_mul,one_mul,zero_mul] using hr
  have hy : LP.Dual A (fun _ => 1) w := by
    refine ⟨hw, fun i => ?_⟩
    obtain ⟨l,hl⟩ := (r.route i).1
    have he := hd _ (r.demand i) _ (hl.1.can (fun _ _ => mem_univ _))
    simpa only [A,ite_mul,one_mul,zero_mul,sum_ite_mem,univ_inter] using he
  simpa only [bill,one_mul] using LP.weak hp hy

theorem realize {f : ↥(rows g D) → K} (hf : Packs c f) :
    ∃ r : Family g D ↥(rows g D), r.Routed c f := by
  have h : ∀ S : ↥(rows g D), ∃ (p : V × V) (T : Finset E),
      p ∈ D ∧ Route g p.1 p.2 T ∧ T ⊆ S.val := by
    intro S
    obtain ⟨p,hp,hs⟩ := mem_rows.mp S.property
    obtain ⟨T,ht,hroute⟩ := minimal hs
    exact ⟨p,T,hp,hroute,ht⟩
  choose p t hpt using h
  refine ⟨⟨p,t,fun S => (hpt S).1,fun S => (hpt S).2.1⟩,hf.1,fun x => ?_⟩
  refine le_trans (sum_le_sum ?_) (hf.2 x)
  intro S _
  change (if x ∈ t S then f S else 0) ≤ (if x ∈ S.val then f S else 0)
  split
  next hx => simp [(hpt S).2.2 hx]
  next => split; exact hf.1 S; exact le_rfl

theorem path_duality (hc : ∀ x, 0 ≤ c x) (he : ∅ ∉ rows g D) :
    ∃ (w : E → K) (f : ↥(rows g D) → K) (r : Family g D ↥(rows g D)),
      Optimal c w f ∧ r.Routed c f ∧
      (∀ (J : Type) [Fintype J] (s : Family g D J) (b : J → K),
        s.Routed c b → ∑ i, b i ≤ ∑ S, f S) := by
  obtain ⟨f,w,h⟩ := strong hc he
  obtain ⟨r,hr⟩ := realize h.1
  exact ⟨w,f,r,h,hr,fun _ _ _ _ hb =>
    (weak_path hb h.2.1 (covers_iff.mp h.2.2.1)).trans_eq h.2.2.2.symm⟩
end Directed.Edge
