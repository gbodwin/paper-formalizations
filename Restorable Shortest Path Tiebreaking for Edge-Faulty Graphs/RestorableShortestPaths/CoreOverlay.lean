import RestorableShortestPaths.CorePreserver
import RestorableShortestPaths.CoreConstructorReal

/-!
# Overlays, last edges, and Algorithm 1

The output is a finite set of actual arcs, viewed as undirected edges when
used for distance queries. For each target we store only the final arc of
each selected path. Consistency recovers every arc of the full overlay. A
source contributes at most one incoming arc per vertex at zero faults.
-/

namespace RestorableShortestPaths

universe u

variable {V : Type u} {G H : Graph V} {s t x y : V} {p q : Route V}
  {ρ : Family V} {f : Nat} {S T : Finset V} {F : Route V}

def Ends (p : Route V) (x t : V) : Prop := ∃ a, p = a ++ [(x,t)]

theorem Ends.unique (h : Ends p x t) (k : Ends p y t) : x = y := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,he⟩ := k
  have := List.append_inj_right' he rfl
  simpa using this

theorem Ends.mem (h : Ends p x t) : (x,t) ∈ p := by
  obtain ⟨a,rfl⟩ := h
  exact List.mem_append_right _ List.mem_cons_self

def Pred (G : Graph V) (ρ : Family V) (f : Nat) (S : Finset V) (t x : V) : Prop :=
  ∃ s ∈ S, ∃ F, Valid G F ∧ F.length ≤ f ∧ Reach (G.without F) s t ∧ Ends (ρ F s t) x t

theorem Pred.adj (h : Pred G ρ f S t x) (hr : RPTS G f ρ) : G.adj x t := by
  obtain ⟨s,_,F,hv,hf,hj,he⟩ := h
  exact G.without_sub F (((hr F hv hf).hit hj).walk.mem_adj he.mem)

theorem RPTS.lower {k : Nat} (hr : RPTS G f ρ) (hk : k ≤ f) : RPTS G k ρ :=
  fun F hv hf => hr F hv (Nat.le_trans hf hk)

theorem FamilyConsistent.lower {k : Nat} (hc : FamilyConsistent G f ρ) (hk : k ≤ f) :
    FamilyConsistent G k ρ := fun F hv hf => hc F hv (Nat.le_trans hf hk)

theorem Pred.of_arc (hc : FamilyConsistent G f ρ) (hs : s ∈ S)
    (hv : Valid G F) (hf : F.length ≤ f) (hw : Walk (G.without F) s t (ρ F s t))
    (he : (x,y) ∈ ρ F s t) : Pred G ρ f S y x := by
  obtain ⟨a,b,heq,ha,hadj,hb⟩ := hw.cutArc he
  have hh : ρ F s t = [] ++ (a ++ [(x,y)]) ++ b := by simpa using heq
  have hxy := ha.append (.single hadj)
  exact ⟨s,hs,F,hv,hf,hxy.reach,a,hc F hv hf (.nil _) hxy hb hh⟩

variable [DecidableEq V]

def graphOf (A : Finset (Arc V)) : Graph V where
  adj x y := x ≠ y ∧ ((x,y) ∈ A ∨ (y,x) ∈ A)
  symm := fun h => ⟨Ne.symm h.1,h.2.symm⟩
  loopless := fun h => h.1 rfl

omit [DecidableEq V] in
theorem graphOf_mono {A B : Finset (Arc V)} (h : A ⊆ B) : Subgraph (graphOf A) (graphOf B) :=
  fun ha => ⟨ha.1,ha.2.imp (@h _) (@h _)⟩

theorem graphOf_union {A B : Finset (Arc V)}
    (ha : Subgraph (graphOf A) G) (hb : Subgraph (graphOf B) G) :
    Subgraph (graphOf (A ∪ B)) G := by
  intro x y h
  rcases h.2 with hx | hy
  · rcases Finset.mem_union.mp hx with h₁ | h₂
    · exact ha ⟨h.1,Or.inl h₁⟩
    · exact hb ⟨h.1,Or.inl h₂⟩
  · rcases Finset.mem_union.mp hy with h₁ | h₂
    · exact ha ⟨h.1,Or.inr h₁⟩
    · exact hb ⟨h.1,Or.inr h₂⟩

variable [Fintype V]

noncomputable def preds (G : Graph V) (ρ : Family V) (f : Nat) (S : Finset V) (t : V) :
    Finset V := by
  classical
  exact Finset.univ.filter (Pred G ρ f S t)

omit [DecidableEq V] in
@[simp] theorem mem_preds : x ∈ preds G ρ f S t ↔ Pred G ρ f S t x := by
  classical
  simp [preds]

noncomputable def overlay (G : Graph V) (ρ : Family V) (f : Nat) (S : Finset V) :
    Finset (Arc V) :=
  Finset.univ.biUnion fun t => (preds G ρ f S t).image (fun x => (x,t))

@[simp] theorem mem_overlay : (x,t) ∈ overlay G ρ f S ↔ Pred G ρ f S t x := by
  simp [overlay]

theorem overlay_sub (hr : RPTS G f ρ) (S : Finset V) :
    Subgraph (graphOf (overlay G ρ f S)) G := by
  intro x y ha
  rcases ha.2 with hx | hy
  · exact (mem_overlay.mp hx).adj hr
  · exact G.symm ((mem_overlay.mp hy).adj hr)

theorem overlay_stores (hr : RPTS G f ρ) (hc : FamilyConsistent G f ρ) (hs : s ∈ S) :
    Stores G (graphOf (overlay G ρ f S)) ρ f s := by
  intro F hv hf t hj
  have hw := ((hr F hv hf).hit hj).walk
  apply hw.transfer
  rintro ⟨x,y⟩ he
  have hpred := Pred.of_arc hc hs hv hf hw he
  have ha := hpred.adj hr
  exact ⟨fun hxy => G.loopless ((show x = y from hxy) ▸ ha),
    Or.inl (mem_overlay.mpr hpred)⟩

/-- The f-fault sourcewise overlay is an S × V preserver. -/
theorem sourcewise (hr : RPTS G f ρ) (hc : FamilyConsistent G f ρ) (S : Finset V) :
    Preserver G (graphOf (overlay G ρ f S)) S Finset.univ f := by
  refine ⟨overlay_sub hr S,?_⟩
  intro F hv hf s hs t _
  apply distance_of_witness (Subgraph.without (overlay_sub hr S) F)
  intro hj
  have hp := (hr F hv hf).hit hj
  exact ⟨_,hp,((overlay_stores hr hc hs) _ hv hf t hj).restrict hp.walk⟩

/-- Theorem 31 correctness. For the extra failure the paths must be
selected by the same (f+1)-restorable family used to form the f-overlay. -/
theorem theorem31_correct (hr : RPTS G (f+1) ρ) (hc : FamilyConsistent G (f+1) ρ)
    (ha : Restorable G (f+1) ρ) (S : Finset V) :
    Preserver G (graphOf (overlay G ρ f S)) S S (f+1) := by
  have hr' : RPTS G f ρ := hr.lower (Nat.le_succ _)
  have hc' : FamilyConsistent G f ρ := hc.lower (Nat.le_succ _)
  have hsub : Subgraph (graphOf (overlay G ρ f S)) G := overlay_sub hr' S
  refine ⟨hsub,?_⟩
  intro F hv hf s hs t ht
  exact (overlay_stores hr' hc' hs).distance_eq
    (overlay_stores hr' hc' ht) hsub hr ha hv hf

noncomputable def pairData (G : Graph V) (ρ : Family V) (f : Nat) (s t : V) :
    Finset (Arc V) := overlay G ρ f {s} ∪ overlay G ρ f {t}

theorem pair_sub (hr : RPTS G f ρ) (s t : V) : Subgraph (graphOf (pairData G ρ f s t)) G :=
  graphOf_union (overlay_sub hr _) (overlay_sub hr _)

/-- Common correctness statement for the pair of outgoing trees in
Algorithm 1 and for the two independently stored labels in Theorem 30. -/
theorem pair_correct (hr : RPTS G (f+1) ρ) (hc : FamilyConsistent G (f+1) ρ)
    (ha : Restorable G (f+1) ρ) (s t : V) (hv : Valid G F) (hf : F.length ≤ f+1) :
    distance ((graphOf (pairData G ρ f s t)).without F) s t = distance (G.without F) s t := by
  have hr' : RPTS G f ρ := hr.lower (Nat.le_succ _)
  have hc' : FamilyConsistent G f ρ := hc.lower (Nat.le_succ _)
  have hs := overlay_stores hr' hc' (Finset.mem_singleton_self s)
  have ht := overlay_stores hr' hc' (Finset.mem_singleton_self t)
  exact (hs.mono (graphOf_mono Finset.subset_union_left)).distance_eq
    (ht.mono (graphOf_mono Finset.subset_union_right)) (pair_sub hr' s t) hr ha hv hf

theorem overlay_count {k : Nat} (h : ∀ t, (preds G ρ f S t).card ≤ k) :
    (overlay G ρ f S).card ≤ Fintype.card V * k := by
  unfold overlay
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _t : V, k := Finset.sum_le_sum (fun t _ => Finset.card_image_le.trans (h t))
    _ = _ := by simp

omit [DecidableEq V] in
theorem pred_zero_singleton (G : Graph V) (ρ : Family V) (s t : V) :
    (preds G ρ 0 {s} t).card ≤ 1 := by
  apply Finset.card_le_one_iff.mpr
  intro x y hx hy
  obtain ⟨u,hu,F,_,hf,_,he⟩ := mem_preds.mp hx
  obtain ⟨v,hv,F',_,hf',_,he'⟩ := mem_preds.mp hy
  obtain rfl := Finset.mem_singleton.mp hu
  obtain rfl := Finset.mem_singleton.mp hv
  obtain rfl := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hf)
  obtain rfl := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hf')
  exact he.unique he'

theorem tree_count (G : Graph V) (ρ : Family V) (s : V) :
    (overlay G ρ 0 {s}).card ≤ Fintype.card V := by
  simpa using overlay_count (pred_zero_singleton G ρ s)

theorem pair_tree_count (G : Graph V) (ρ : Family V) (s t : V) :
    (pairData G ρ 0 s t).card ≤ 2 * Fintype.card V := by
  unfold pairData
  apply (Finset.card_union_le _ _).trans
  have := tree_count G ρ s
  have := tree_count G ρ t
  omega

/-- What Algorithm 1 reduces to the single-pair routine. This theorem
establishes correctness and the actual subproblem size, not its runtime. -/
theorem theorem29_reduction (G : Graph V) :
    ∃ ρ, RPTS G 1 ρ ∧ Stable G 1 ρ ∧ FamilyConsistent G 1 ρ ∧ Restorable G 1 ρ ∧
      ∀ s t, (pairData G ρ 0 s t).card ≤ 2 * Fintype.card V ∧
        ∀ e : Arc V, G.adj e.1 e.2 →
          distance ((graphOf (pairData G ρ 0 s t)).delete e) s t = distance (G.delete e) s t := by
  obtain ⟨ρ,hr,hs,hc,ha⟩ := exists_family G (finiteVertices.edges G) 1
  refine ⟨ρ,hr,hs,hc,ha,fun s t => ⟨pair_tree_count G ρ s t,?_⟩⟩
  intro e he
  exact pair_correct (f := 0) hr hc ha s t (F := [e]) (by simp [Valid,he]) (by simp)

end RestorableShortestPaths
