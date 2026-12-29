import Directed.EdgeGuarantee

namespace Directed.Split
open Finset
variable {V K : Type} {G : V → V → Prop}

abbrev Link (G : V → V → Prop) := {p : V × V // G p.1 p.2}
abbrev Label (G : V → V → Prop) := V ⊕ Link G

def graph (G : V → V → Prop) : Edge.Graph (V × Bool) (Label G) where
  src := Sum.elim (fun x => (x,false)) (fun p => (p.val.1,true))
  dst := Sum.elim (fun x => (x,true)) (fun p => (p.val.2,false))

variable [Fintype V] [DecidableEq V]

def nodes (S : Finset (Label G)) := univ.filter (fun x => Sum.inl x ∈ S)

private def Inv (G : V → V → Prop) (U : Finset V) (b : V) (z : V × Bool) : Prop :=
  if z.2 then Can G U z.1 b else z.1 = b ∨ (z.1 ∈ U ∧ Can G U z.1 b)

theorem project {S : Finset (Label G)} {a b : V}
    (h : Edge.Walk (graph G) S (a,true) (b,false)) : Can G (nodes S) a b := by
  have next : ∀ x y, Edge.via (graph G) S x y → Inv G (nodes S) b y → Inv G (nodes S) b x := by
    rintro _ _ ⟨e,he,rfl,rfl⟩
    cases e with
    | inl x =>
      change Can G (nodes S) x b → x = b ∨ (x ∈ nodes S ∧ Can G (nodes S) x b)
      exact fun h => .inr ⟨mem_filter.mpr ⟨mem_univ _,he⟩,h⟩
    | inr p =>
      change (p.val.2 = b ∨ (p.val.2 ∈ nodes S ∧ Can G (nodes S) p.val.2 b)) →
        Can G (nodes S) p.val.1 b
      rintro (e | ⟨hm,hc⟩)
      · rw [← e]
        exact .edge p.property
      · exact .step p.property hm hc
  have aux : ∀ x y, Can (Edge.via (graph G) S) univ x y → Inv G (nodes S) b y →
      Inv G (nodes S) b x := by
    intro x y hc
    induction hc with
    | refl => exact id
    | edge e => exact next _ _ e
    | step e _ _ ih => exact fun hy => next _ _ e (ih hy)
  exact aux _ _ h (by simp [Inv])

omit [DecidableEq V] in
theorem lift {S : Finset V} {a b : V} (h : Can G S a b) (hne : a ≠ b)
    {T : Finset (Label G)} (hi : ∀ x ∈ S, Sum.inl x ∈ T)
    (ht : ∀ p : Link G, Sum.inr p ∈ T) :
    Edge.Walk (graph G) T (a,true) (b,false) := by
  have jump (u v : V) (e : G u v) : Edge.via (graph G) T (u,true) (v,false) :=
    ⟨.inr ⟨(u,v),e⟩,ht _,rfl,rfl⟩
  induction h with
  | refl => contradiction
  | edge e => exact Can.edge (jump _ _ e)
  | @step a x b e hx _ ih =>
    by_cases he : x = b
    · subst x
      exact Can.edge (jump _ _ e)
    exact Can.step (jump _ _ e) (mem_univ _) (Can.step
      (v := (x,true)) ⟨.inl x,hi x hx,rfl,rfl⟩ (mem_univ _) (ih he))

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] {w c : V → K}

def extend (c : V → K) (t : K) : Label G → K := Sum.elim c (fun _ => t)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem payment (c : V → K) (t : K) (S : Finset (Label G)) :
    ∑ x ∈ S, extend c t x = (∑ x ∈ nodes S, c x) + ∑ x ∈ S, (extend (fun _ => 0) t x) := by
  have he : ∑ x ∈ nodes S, c x = ∑ x ∈ S, extend c 0 x := by
    classical
    have h1 : (nodes S).image Sum.inl = S.filter (fun z => z.isLeft) := by
      ext z
      cases z <;> simp [nodes]
    have h := sum_image (s := nodes S) (g := Sum.inl (β := Link G))
      (f := extend (G := G) c 0) (by exact fun _ _ _ _ h => Sum.inl.inj h)
    rw [h1,sum_filter] at h
    refine h.symm.trans (sum_congr rfl ?_)
    intro z _
    cases z <;> simp [extend]
  rw [he,← sum_add_distrib]
  exact sum_congr rfl fun z _ => by cases z <;> simp [extend]

theorem far {a b : V} (G : V → V → Prop) (h : Far G w a b) :
    Edge.Far (graph G) (extend w 0) (a,true) (b,false) := by
  intro S hs
  rw [payment]
  exact (h _ (project hs)).trans (le_add_of_nonneg_right (sum_nonneg fun x _ => by
    cases x <;> simp [extend]))


/-- At transition price equal to the cost of *all* vertices, an output cutting
even one transition can be replaced by all vertices without increasing cost. -/
theorem pull (G : V → V → Prop) (hc : ∀ x, 0 ≤ c x) {Z : Finset (Label G)}
    (hz : Edge.Cuts (graph G) (extend w 0) Z) :
    ∃ X : Finset V, Cuts G w X ∧ ∑ x ∈ X, c x ≤ ∑ e ∈ Z, extend c (∑ v, c v) e := by
  classical
  have h0 : 0 ≤ ∑ v, c v := sum_nonneg fun v _ => hc v
  by_cases e : ∃ p : Link G, Sum.inr p ∈ Z
  · obtain ⟨p,hp⟩ := e
    refine ⟨univ,?_,?_⟩
    · intro a b hf S hs
      have hne : S ≠ ∅ := by
        rintro rfl
        exact one_pos.not_ge (by simpa only [sum_empty] using hf ∅ hs : (1:K) ≤ 0)
      obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hne
      exact ⟨x,hx,mem_univ _⟩
    · exact single_le_sum (f := extend c (∑ v, c v)) (fun i _ => by
        cases i with
        | inl x => exact hc x
        | inr _ => exact h0) hp
  push Not at e
  refine ⟨nodes Z,?_,?_⟩
  · intro a b hf S hs
    have hne : a ≠ b := by
      rintro rfl
      exact one_pos.not_ge (by simpa only [sum_empty] using hf ∅ (.refl a) : (1:K) ≤ 0)
    by_contra! bad
    let : Fintype (Link G) := Fintype.ofFinite _
    obtain ⟨i,hi,hi'⟩ := hz _ _ (far G hf) Zᶜ (lift hs hne
      (fun x hx => mem_compl.mpr (fun h => bad _ hx (mem_filter.mpr ⟨mem_univ _,h⟩)))
      (fun p => mem_compl.mpr (e p)))
    exact mem_compl.mp hi hi'
  · rw [payment]
    exact le_add_of_nonneg_right (sum_nonneg fun x _ => by
      cases x with
      | inl _ => exact le_rfl
      | inr _ => exact h0)

def EdgeBound (n : ℕ) (W A : K) : Prop :=
  ∀ (U E : Type) [Fintype U] [Fintype E] (g : Edge.Graph U E) (c w : E → K),
    Fintype.card U ≤ n → (∀ x, 0 ≤ c x) → (∀ x, 0 ≤ w x) → (∑ x, w x) ≤ W →
    ∃ X : Finset E, Edge.Cuts g w X ∧ ∑ x ∈ X, c x ≤ bill c w * A

/-- Finite Theorem 31 with zero costs allowed. -/
theorem reverse {n : ℕ} {W A : K} (solve : EdgeBound (2*n) W A) : VertexBound n W A := by
  classical
  intro U _ H price wt hn hc hw hW
  let c' : Label H → K := extend price (∑ v, price v)
  let w' : Label H → K := extend wt 0
  have hn' : Fintype.card (U × Bool) ≤ 2*n := by
    simpa [Fintype.card_prod,mul_comm] using Nat.mul_le_mul_left 2 hn
  have hc' : ∀ x, 0 ≤ c' x := by
    rintro (v|p)
    · exact hc v
    · exact sum_nonneg fun v _ => hc v
  have hw' : ∀ x, 0 ≤ w' x := by
    rintro (v|p)
    · exact hw v
    · exact le_rfl
  let : Fintype (Link H) := Fintype.ofFinite _
  have hW' : ∑ x, w' x ≤ W := by
    rw [Fintype.sum_sum_type]
    simpa [w',extend] using hW
  have hb : bill c' w' = bill price wt := by
    unfold bill
    rw [Fintype.sum_sum_type]
    simp [c',w',extend]
  obtain ⟨Z,hz,hcost⟩ := solve _ _ (graph H) c' w' hn' hc' hw' hW'
  obtain ⟨X,hx,hcX⟩ := pull H hc hz
  rw [hb] at hcost
  exact ⟨X,hx,hcX.trans hcost⟩

end Directed.Split
