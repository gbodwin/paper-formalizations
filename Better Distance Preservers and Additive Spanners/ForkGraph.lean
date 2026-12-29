import Orientation
namespace Better.Fork
open Finset
abbrev Node (k : ℕ) := Bool ⊕ Bool × Fin k
variable {k : ℕ}
abbrev x : Node k := .inl false
abbrev w : Node k := .inl true
abbrev a (i : Fin k) : Node k := .inr (false,i)
abbrev y (i : Fin k) : Node k := .inr (true,i)

def link : Node k → Node k → Prop
  | .inl b, .inr (c,_) | .inr (c,_), .inl b => b = true ∨ c = false
  | _,_ => False

def graph (k : ℕ) : SimpleGraph (Node k) where
  Adj := link
  symm := by constructor;rintro (b|⟨b,i⟩) (c|⟨c,j⟩) <;> exact id
  loopless := ⟨by rintro (b|⟨c,i⟩) <;> exact id⟩

def sources (k : ℕ) : Finset (Node k) := {x,w}
def targets (k : ℕ) : Finset (Node k) := univ.image Sum.inr
def demands (k : ℕ) : Arcs (Node k) := sources k ×ˢ targets k

theorem sizes (k : ℕ) :
    Fintype.card (Node k) = 2+2*k ∧ (sources k).card = 2 ∧ (demands k).card = 4*k := by
  have s : (sources k).card = 2 := by simp [sources,x,w]
  refine ⟨by simp [Node],s,?_⟩
  rw [demands,card_product,s,targets,card_image_of_injective _ Sum.inr_injective]
  simp;ring

theorem across (b c : Bool) (i : Fin k) :
    (Sum.inl b,Sum.inr (c,i)) ∈ demands k := by
  apply mem_product.mpr
  exact ⟨by cases b <;> simp [sources,x,w],mem_image.mpr ⟨_,mem_univ _,rfl⟩⟩

theorem connected (i : Fin k) : ∀ u v, (graph k).Reachable u v := by
  have all (v : Node k) : (graph k).Reachable w v := by
    rcases v with (b|⟨c,j⟩)
    · exact (show (graph k).Adj w (a i) from Or.inl rfl).reachable.trans
        (show (graph k).Adj (a i) (.inl b) from Or.inr rfl).reachable
    exact (show (graph k).Adj w (.inr (c,j)) from Or.inl rfl).reachable
  exact fun u v => (all u).symm.trans (all v)

theorem diameter (i : Fin k) : Diameter (arcs (graph k)) (sources k) 2 := by
  intro u v hu hv
  have step (z : Node k) (hz : z ∈ sources k) : (graph k).Adj z (a i) := by
    simp only [sources,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl <;> exact Or.inr rfl
  exact ⟨2,le_rfl,⟨(Walk.one (mem_arcs.mpr (step u hu))).join
    (Walk.one (mem_arcs.mpr (step v hv).symm))⟩⟩

/-- Every edge is necessary for an adjacent pair oriented from a source. -/
theorem full (π : Scheme (graph k)) : overlay π (demands k) = (graph k).edgeSet := by
  obtain ⟨H,eq,le,_⟩ := overlay_preserves π (demands k)
  refine Set.Subset.antisymm (eq ▸ SimpleGraph.edgeSet_mono le) ?_
  intro e
  induction e using Sym2.inductionOn with
  | _ u v =>
    intro h
    have adj := (graph k).mem_edgeSet.mp h
    rcases u with b|⟨b,i⟩ <;> rcases v with c|⟨c,j⟩
    · exact False.elim adj
    · exact direct_overlay π _ _ _ (across b c j) adj
    · rw [Sym2.eq_swap]
      exact direct_overlay π _ _ _ (across c b i) adj.symm
    · exact False.elim adj
end Better.Fork
