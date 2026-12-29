import GreedyShortcuts.ChainCoverFlowReduction
import GreedyShortcuts.ChainCoverFlowDual
namespace ShortcutRAM.Dense
open GreedyShortcuts DirectedPaths ChainUnion ChainCoverFlow CanonicalSegments ChainCover
open SimpleGraph LinearDistancePreservers.ConsistentTiebreaking

variable {V : Type} [Fintype V] [DecidableEq V] {G : V → V → Prop} {k : ℕ}

theorem reaches_mem {s t : V} (p : DWalk s t) (hp : Allowed G p) (v : V)
    (hv : v ∈ p.support) : Reachable G s v := by
  induction p with
  | nil =>
    simp at hv; subst v; exact reachable_refl _ _
  | @cons s u t h q ih =>
    obtain ⟨h1,h2⟩ := (allowed_cons _ _ _).mp hp
    rcases List.mem_cons.mp hv with rfl|he
    · exact reachable_refl _ _
    exact reachable_trans (reachable_edge h1) (ih h2 he)

theorem ordered {s t : V} (p : DWalk s t) (hp : Allowed G p) :
    p.support.Pairwise (Reachable G) := by
  induction p with
  | nil => simp
  | @cons s u t h q ih =>
    obtain ⟨h1,h2⟩ := (allowed_cons _ _ _).mp hp
    exact List.pairwise_cons.mpr ⟨fun v hv => reachable_trans (reachable_edge h1)
      (reaches_mem q h2 v hv),ih h2⟩

abbrev UnitPath (V : Type) [DecidableEq V] := DWalk (.source : Vertex V) .sink
def marks (p : UnitPath V) := p.support.filterMap Vertex.asMark

theorem mark_order (acyc : Acyclic G) (p : UnitPath V) (hp : Allowed (edge G) p) :
    (marks p).Pairwise (fun u v => u ≠ v ∧ Reachable G u v) := by
  have path := ChainDistance.Context.allowed_isPath (split_acyclic acyc) p hp
  have ne : p.support.Pairwise (· ≠ ·) := path.support_nodup
  have pairs := (ordered p hp).and ne
  rw [marks,List.pairwise_filterMap]
  refine pairs.imp ?_
  intro x y h u hu v hv
  rw [Vertex.asMark_eq_some] at hu hv
  subst x y
  exact ⟨fun eq => h.2 (congrArg Vertex.mark eq),reachable_projects h.1⟩

def row (acyc : Acyclic G) (p : UnitPath V) (hp : Allowed (edge G) p) : Chain G where
  length := (marks p).length
  node := (marks p).get
  injective := (show (marks p).Nodup from (mark_order acyc p hp).imp (fun h => h.1)).injective_get
  forward i j hij := (List.pairwise_iff_getElem.mp (mark_order acyc p hp)
    i.val j.val i.isLt j.isLt hij).2

theorem visit {s t : Vertex V} (p : DWalk s t) (hp : Allowed (edge G) p) (v : V) :
    Vertex.mark v ∈ p.support ↔ Vertex.mark v = s ∨
    0 < ChainCoverFlow.traverse p (Vertex.entry v) (Vertex.mark v) := by
  induction p with
  | nil => simp [ChainCoverFlow.traverse]
  | @cons s u t h q ih =>
    obtain ⟨h1,h2⟩ := (allowed_cons _ _ _).mp hp
    rw [Walk.support_cons,List.mem_cons,ih h2,ChainCoverFlow.traverse]
    by_cases he : Vertex.mark v = u
    · subst u
      have eq := (edge_into_mark G s v).mp h1
      simp [eq]
    · simp [he]

theorem mem_row (acyc : Acyclic G) (p : UnitPath V) (hp : Allowed (edge G) p) (v : V) :
    v ∈ (row acyc p hp).support ↔ 0 < ChainCoverFlow.traverse p (Vertex.entry v) (Vertex.mark v) := by
  simp only [Chain.support,Finset.mem_image,Finset.mem_univ,true_and]
  change (∃ i, (marks p).get i = v) ↔ _
  rw [← List.mem_iff_get,marks]
  simp only [List.mem_filterMap,Vertex.asMark_eq_some,exists_eq_right,visit p hp]
  simp [Vertex.mark]

end ShortcutRAM.Dense
