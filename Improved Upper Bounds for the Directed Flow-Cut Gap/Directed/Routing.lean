import Directed.Paths

namespace Directed
open Finset

variable {V K : Type} [Fintype V] [LinearOrder V] [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {G : V → V → Prop} [DecidableRel G]
    {D : Finset (V × V)} {c w : V → K}

/-- A finite list indexed by an arbitrary finite type, allowing repeated paths. -/
structure Routes (G : V → V → Prop) (D : Finset (V × V)) (I : Type) where
  pair : I → V × V
  path : I → List V
  valid : ∀ i, pair i ∈ D
  simple : ∀ i, Simple G (pair i).1 (pair i).2 (path i)

variable {I : Type} [Fintype I]

def Routes.Routed (r : Routes G D I) (c : V → K) (f : I → K) :=
  (∀ i, 0 ≤ f i) ∧ ∀ x, ∑ i, (if x ∈ r.path i then f i else 0) ≤ c x

omit [DecidableRel G] in
theorem routes_weak {r : Routes G D I} {f : I → K} (hr : r.Routed c f)
    (hw : ∀ x, 0 ≤ w x) (hd : ∀ p ∈ D, Far G w p.1 p.2) :
    ∑ i, f i ≤ bill c w := by
  let A : V → I → K := fun x i => if x ∈ r.path i then 1 else 0
  have hp : LP.Primal A c f := by
    simpa only [LP.Primal,Routes.Routed,A,ite_mul,one_mul,zero_mul] using hr
  have hy : LP.Dual A (fun _ => 1) w := by
    refine ⟨hw, fun i => ?_⟩
    have he := (far_simple hw).mp (hd _ (r.valid i)) _ (r.simple i)
    simpa only [A,ite_mul,one_mul,zero_mul,← List.mem_toFinset,sum_ite_mem,univ_inter] using he
  simpa only [bill,one_mul] using LP.weak hp hy

theorem realize {f : ↥(rows G D) → K} (hf : Packs c f) :
    ∃ r : Routes G D ↥(rows G D), r.Routed c f := by
  have h : ∀ S : ↥(rows G D), ∃ (p : V × V) (l : List V),
      p ∈ D ∧ Simple G p.1 p.2 l ∧ ∀ x ∈ l, x ∈ S.val := by
    intro S
    obtain ⟨p,hp,hs⟩ := mem_rows.mp S.property
    obtain ⟨l,hl,hsub⟩ := hs.simple
    exact ⟨p,l,hp,hl,hsub⟩
  choose p l hpl using h
  refine ⟨⟨p,l,fun S => (hpl S).1,fun S => (hpl S).2.1⟩,hf.1,fun x => ?_⟩
  refine le_trans (sum_le_sum ?_) (hf.2 x)
  intro S _
  change (if x ∈ l S then f S else 0) ≤ (if x ∈ S.val then f S else 0)
  split
  next hx => simp [(hpl S).2.2 x hx]
  next => split; exact hf.1 S; exact le_rfl

/-- The maximum ranges over every finite family of genuine simple paths.
The minimizing weights cover exactly the requested demands (possibly more). -/
theorem path_duality (hc : ∀ x, 0 ≤ c x) (he : ∅ ∉ rows G D) :
    ∃ (w : V → K) (f : ↥(rows G D) → K) (r : Routes G D ↥(rows G D)),
      (∀ x, 0 ≤ w x) ∧ (∀ p ∈ D, Far G w p.1 p.2) ∧ r.Routed c f ∧
      ∑ S, f S = bill c w ∧
      (∀ (J : Type) [Fintype J] (s : Routes G D J) (g : J → K),
        s.Routed c g → ∑ i, g i ≤ ∑ S, f S) ∧
      (∀ u : V → K, (∀ x, 0 ≤ u x) → (∀ p ∈ D, Far G u p.1 p.2) → bill c w ≤ bill c u) := by
  obtain ⟨f,w,h⟩ := strong hc he
  obtain ⟨r,hr⟩ := realize h.1
  have hd := covers_iff.mp h.2.2.1
  exact ⟨w,f,r,h.2.1,hd,hr,h.2.2.2,fun _ _ _ _ hg =>
    (routes_weak hg h.2.1 hd).trans_eq h.2.2.2.symm,
    fun u hu he' => h.bounds.2 u hu (covers_iff.mpr he')⟩

theorem invalid_iff : ∅ ∈ rows G D ↔ ∃ p ∈ D, p.1 = p.2 ∨ G p.1 p.2 := by
  rw [mem_rows]
  constructor
  · rintro ⟨⟨a,b⟩,hp,hc⟩
    refine ⟨(a,b),hp,?_⟩
    change Can G ∅ a b at hc
    cases hc with
    | refl => exact .inl rfl
    | edge e => exact .inr e
    | step _ h _ => simp at h
  · rintro ⟨⟨a,b⟩,hp,hc⟩
    refine ⟨(a,b),hp,?_⟩
    change a = b ∨ G a b at hc
    rcases hc with rfl | h
    · exact .refl _
    · exact .edge h
end Directed
