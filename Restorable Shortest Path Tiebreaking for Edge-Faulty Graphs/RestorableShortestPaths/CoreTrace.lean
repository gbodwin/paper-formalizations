import RestorableShortestPaths.CoreOverlay

/-!
# Encoding relevant failures by distance from the target

For Theorem 26, start with a selected s-to-t path and insert one failed
edge on it whenever possible. Each step records the number of arcs *after*
that traversal on the current path. The index and the preceding path
determine the edge, including its orientation. Once no remaining failure
is relevant, stability recovers the desired path. The scheme must be
indexed by sets of failures, so two presentations of the same deletion
have the same answer. Generated schemes have this property automatically.
-/

namespace RestorableShortestPaths

universe u w

variable {V : Type u} {G : Graph V} {ρ : Family V} {s t x y : V} {f k : Nat}
  {R F F' p q : Route V} {e a : Arc V} {I : List Nat}

def SetIndexed (G : Graph V) (f : Nat) (ρ : Family V) : Prop :=
  ∀ F F', Valid G F → F.length ≤ f → Valid G F' → F'.length ≤ f →
    G.without F = G.without F' → ρ F = ρ F'

theorem Generates.setIndexed {W : Type w} [Lean.Grind.AddCommMonoid W] [LE W]
    {wgt : Arc V → W} (h : Generates G f wgt ρ) : SetIndexed G f ρ :=
  fun _ _ hv hf hv' hf' he => h.ext hv hf hv' hf' he

theorem SetIndexed.lower (he : SetIndexed G f ρ) (hk : k ≤ f) : SetIndexed G k ρ :=
  fun _ _ hv hf hv' hf' => he _ _ hv (hf.trans hk) hv' (hf'.trans hk)

theorem Stable.lower (hs : Stable G f ρ) (hk : k ≤ f) : Stable G k ρ :=
  fun _ hv hf => hs _ hv (Nat.lt_of_lt_of_le hf hk)

theorem valid_append : Valid G (R ++ F) ↔ Valid G R ∧ Valid G F :=
  List.forall_mem_append

theorem Graph.without_more (G : Graph V) (R F : Route V) :
    Subgraph (G.without (R ++ F)) (G.without F) := by
  intro x y ha
  obtain ⟨h,hf⟩ := (Graph.without_adj _).mp ha
  exact (Graph.without_adj _).mpr ⟨h,(List.forall_mem_append.mp hf).2⟩

theorem Graph.move_failure (G : Graph V) (A B F : Route V) (h : SameEdge e a) :
    G.without ((A ++ e :: B) ++ F) = G.without ((A ++ B) ++ a :: F) := by
  ext x y
  have hh : SameEdge e (x,y) ↔ SameEdge a (x,y) :=
    ⟨sameEdge_trans (sameEdge_symm h),sameEdge_trans h⟩
  simp only [Graph.without_adj,List.forall_mem_append,List.forall_mem_cons,hh]
  grind

theorem Graph.commute_failure (G : Graph V) (R F : Route V) (e : Arc V) :
    G.without (R ++ e :: F) = (G.without (R ++ F)).delete e := by
  ext x y
  rw [Graph.without_adj]
  change _ ↔ ((G.without (R ++ F)).adj x y ∧ ¬ SameEdge e (x,y))
  simp only [Graph.without_adj,List.forall_mem_append,List.forall_mem_cons]
  grind

theorem Stable.prepend (hs : Stable G f ρ) (hv : Valid G (R ++ F)) (hf : (R ++ F).length ≤ f)
    (hw : Walk (G.without (R ++ F)) s t (ρ F s t)) : ρ (R ++ F) s t = ρ F s t := by
  induction R with
  | nil => rfl
  | cons e R ih =>
    have hv' : Valid G (e :: (R ++ F)) := hv
    have hf' : (R ++ F).length < f := hf
    have hw' : Walk ((G.without (R ++ F)).delete e) s t (ρ F s t) := hw
    have hprev := ih hv'.tail (Nat.le_of_lt hf') hw'.of_delete.1
    have hfree : Avoids (ρ (R ++ F) s t) e := hprev.symm ▸ hw'.of_delete.2
    exact (hs _ hv'.tail hf' e (hv' _ List.mem_cons_self) s t hfree).symm.trans hprev

namespace Counting

/-- Indices and failures are both in reverse insertion order. -/
inductive Chain (G : Graph V) (ρ : Family V) (s t : V) : Route V → List Nat → Prop
  | nil : Chain G ρ s t [] []
  | step {F : Route V} {I : List Nat} {a b : Route V} {e : Arc V} {i : Nat} :
      Chain G ρ s t F I → Shortest (G.without F) s t (ρ F s t) →
      ρ F s t = a ++ e :: b → i = b.length → Chain G ρ s t (e :: F) (i :: I)

theorem Chain.length (h : Chain G ρ s t F I) : I.length = F.length := by
  induction h with
  | nil => rfl
  | step _ _ _ _ ih => exact congrArg Nat.succ ih

theorem Chain.valid (h : Chain G ρ s t F I) : Valid G F := by
  induction h with
  | nil => simp [Valid]
  | @step F I a b e i _ hp he _ ih =>
    rw [he] at hp
    exact ih.cons (G.without_sub F (hp.walk.mem_adj
      (List.mem_append_right a List.mem_cons_self)))

theorem Chain.unique (h : Chain G ρ s t F I) (h' : Chain G ρ s t F' I) : F = F' := by
  induction h generalizing F' with
  | nil => cases h'; rfl
  | @step F I a b e i _ _ he hi ih =>
    cases h' with
    | @step F' _ a' b' e' _ hprev _ he' hi' =>
      obtain rfl := ih hprev
      have hh : (e :: b) = e' :: b' :=
        List.append_inj_right' (he.symm.trans he') (by simp only [List.length_cons]; omega)
      rw [(List.cons.inj hh).1]

private theorem blocked (hw : Walk (G.without F) s t p)
    (hn : ¬ Walk (G.without (R ++ F)) s t p) :
    ∃ e ∈ R, ∃ a ∈ p, SameEdge e a := by
  apply Classical.byContradiction
  intro h
  apply hn
  apply hw.transfer
  intro a ha
  obtain ⟨h₁,h₂⟩ := (Graph.without_adj F).mp (hw.mem_adj ha)
  exact (Graph.without_adj _).mpr ⟨h₁,List.forall_mem_append.mpr
    ⟨fun e he hs => h ⟨e,he,a,ha,hs⟩,h₂⟩⟩

private theorem extend_chain (hr : RPTS G f ρ) (hs : Stable G f ρ) (hi : SetIndexed G f ρ)
    (m : Nat) (hm : R.length = m) (hc : Chain G ρ s t F I)
    (hv : Valid G (R ++ F)) (hf : (R ++ F).length ≤ f) (hj : Reach (G.without (R ++ F)) s t) :
    ∃ F' I', Chain G ρ s t F' I' ∧ F'.length ≤ f ∧
      Reach (G.without F') s t ∧ ρ F' s t = ρ (R ++ F) s t := by
  induction m using Nat.strongRecOn generalizing R F I with
  | ind m ih =>
    have hj' := hj.mono (G.without_more R F)
    have hf' : F.length ≤ f := by rw [List.length_append] at hf; omega
    have hp := (hr F hc.valid hf').hit hj'
    by_cases hw : Walk (G.without (R ++ F)) s t (ρ F s t)
    · exact ⟨F,I,hc,hf',hj',(hs.prepend hv hf hw).symm⟩
    obtain ⟨e,he,a,ha,hsa⟩ := blocked hp.walk hw
    obtain ⟨A,B,rfl⟩ := List.mem_iff_append.mp he
    obtain ⟨l,r,heq⟩ := List.mem_iff_append.mp ha
    have hc' : Chain G ρ s t (a :: F) (r.length :: I) := .step hc hp heq rfl
    have hv' : Valid G ((A ++ B) ++ a :: F) := by
      obtain ⟨hvA,hvB⟩ := valid_append.mp (valid_append.mp hv).1
      exact valid_append.mpr ⟨valid_append.mpr ⟨hvA,hvB.tail⟩,hc'.valid⟩
    have hf'' : ((A ++ B) ++ a :: F).length ≤ f := by
      simp only [List.length_append,List.length_cons] at hf ⊢
      omega
    have hg := G.move_failure A B F hsa
    have hj'' : Reach (G.without ((A ++ B) ++ a :: F)) s t := hg ▸ hj
    have hlt : (A ++ B).length < m := by
      simp only [List.length_append,List.length_cons] at hm ⊢
      omega
    obtain ⟨F',I',hch,hl,hj₁,hs₁⟩ := ih _ hlt rfl hc' hv' hf'' hj''
    exact ⟨F',I',hch,hl,hj₁,hs₁.trans (congrFun (congrFun (hi _ _ hv' hf'' hv hf hg.symm) s) t)⟩

theorem chain_of_choice (hr : RPTS G f ρ) (hs : Stable G f ρ) (hi : SetIndexed G f ρ)
    (hv : Valid G F) (hf : F.length ≤ f) (hj : Reach (G.without F) s t) :
    ∃ F' I, Chain G ρ s t F' I ∧ F'.length ≤ f ∧
      Reach (G.without F') s t ∧ ρ F' s t = ρ F s t := by
  simpa only [List.append_nil] using extend_chain hr hs hi (R := F) F.length rfl
    (Chain.nil (s := s) (t := t)) (by simpa using hv) (by simpa using hf) (by simpa using hj)

end Counting

end RestorableShortestPaths
