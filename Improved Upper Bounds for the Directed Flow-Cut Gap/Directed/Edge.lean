import Directed.Guarantee

namespace Directed.Edge
open Finset

/-- Edge labels allow parallel arcs. -/
structure Graph (V E : Type) where
  src : E → V
  dst : E → V

variable {V E P K : Type} [Fintype V] [Fintype E]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def via (g : Graph V E) (S : Finset E) (a b : V) :=
  ∃ e ∈ S, g.src e = a ∧ g.dst e = b

def Walk (g : Graph V E) (S : Finset E) (a b : V) := Can (via g S) univ a b

def Far (g : Graph V E) (w : E → K) (a b : V) :=
  ∀ S : Finset E, Walk g S a b → 1 ≤ ∑ x ∈ S, w x

def Cuts (g : Graph V E) (w : E → K) (X : Finset E) :=
  ∀ a b, Far g w a b → ∀ S : Finset E, Walk g S a b → ∃ e ∈ S, e ∈ X

variable {g : Graph V E} {a b : V} {S T : Finset E} {w c : E → K}

omit [Fintype E] in
theorem Walk.mono (h : Walk g S a b) (hs : S ⊆ T) : Walk g T a b := by
  unfold Walk at *
  induction h with
  | refl => exact .refl _
  | edge e =>
    obtain ⟨x,hx,he⟩ := e
    exact .edge ⟨x,hs hx,he⟩
  | step e hv _ ih =>
    obtain ⟨x,hx,he⟩ := e
    exact .step ⟨x,hs hx,he⟩ hv ih

omit [Fintype E] in
theorem shrink_trace {l : List V} (h : Trace (via g S) a b l) (hn : (a::l).Nodup) :
    ∃ T ⊆ S, Walk g T a b ∧ Set.InjOn g.src ↑T ∧ ∀ e ∈ T, g.src e ∈ a::l := by
  classical
  induction h with
  | stay => exact ⟨∅,empty_subset _,Can.refl _,by simp,by simp⟩
  | edge e =>
    obtain ⟨x,hx,he⟩ := e
    exact ⟨{x},singleton_subset_iff.mpr hx,Can.edge ⟨x,mem_singleton_self _,he⟩,
      by simp,by simp [he.1]⟩
  | @step a b v l e _ ih =>
    obtain ⟨x,hx,he⟩ := e
    obtain ⟨ha,hn'⟩ := List.nodup_cons.mp hn
    obtain ⟨T,ht,hc,hin,hsub⟩ := ih hn'
    refine ⟨insert x T,insert_subset hx ht,
      Can.step ⟨x,mem_insert_self _ _,he⟩ (mem_univ _) (hc.mono (subset_insert _ _)),?_,?_⟩
    · intro i hi j hj hij
      rcases mem_insert.mp hi with ei | hiT <;> rcases mem_insert.mp hj with ej | hjT
      · exact ei.trans ej.symm
      · exact (ha ((hij.symm.trans ((congrArg g.src ei).trans he.1)) ▸ hsub _ hjT)).elim
      · exact (ha ((hij.trans ((congrArg g.src ej).trans he.1)) ▸ hsub _ hiT)).elim
      · exact hin hiT hjT hij
    · intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact List.mem_cons.mpr (.inl he.1)
      · exact List.mem_cons_of_mem _ (hsub y hy)

omit [Fintype E] in
theorem shrink (h : Walk g S a b) :
    ∃ T ⊆ S, Walk g T a b ∧ Set.InjOn g.src ↑T ∧ T.card ≤ Fintype.card V := by
  classical
  obtain ⟨l,⟨hl,hn,ha,_,_⟩,_⟩ := Can.simple h
  obtain ⟨T,ht,hc,hin,_⟩ := shrink_trace hl (List.nodup_cons.mpr ⟨ha,hn⟩)
  exact ⟨T,ht,hc,hin,(card_image_of_injOn hin).symm.trans_le (card_le_univ _)⟩
end Directed.Edge
