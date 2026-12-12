import DirectedFlowCutGap.MinimalForbiddenCover

/-! Partition a retained support by mutual reachability. A return
path forces every edge of the forward walk to stay within one class. -/
namespace DirectedFlowCutGap.ForbiddenComponents
open ProtectedForest (Goes)
open ForbiddenReach (keep Covers)
open RationalExactEdgeOracle (Edge)
variable {n : ℕ} {V : Type}

theorem compose {G : Digraph V} {u v t : V} (p : Goes G u v) (q : Goes G v t) :
    Goes G u t := by
  obtain ⟨left⟩ := p
  obtain ⟨right⟩ := q
  exact ⟨left.append right⟩

theorem reroute {G : Digraph V} {B C : Finset (V × V)} (routes : Covers G B C)
    {s t : V} (path : Goes (keep G B) s t) : Goes (keep G C) s t := by
  obtain ⟨p⟩ := path
  exact ForbiddenReach.replace (F:=keep G B) (fun u v h => routes u v h.1 h.2) p

noncomputable section
open Classical

def block (F : Digraph (Fin n)) (s : Fin n) :=
  Finset.univ.filter fun v => Goes F s v ∧ Goes F v s

theorem inhabited (F : Digraph (Fin n)) (s : Fin n) : (block F s).Nonempty :=
  ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨.refl _⟩,⟨.refl _⟩⟩⟩

def root (F : Digraph (Fin n)) (s : Fin n) :=
  (block F s).min' (inhabited F s)

theorem paths (F : Digraph (Fin n)) (s : Fin n) :
    Goes F s (root F s) ∧ Goes F (root F s) s :=
  (Finset.mem_filter.mp (Finset.min'_mem (block F s) (inhabited F s))).2

theorem same {F : Digraph (Fin n)} {s t : Fin n} (st : Goes F s t) (ts : Goes F t s) :
    root F s = root F t := by
  have eq : block F s = block F t := by
    ext u
    simp only [block,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · exact fun h => ⟨compose ts h.1,compose h.2 st⟩
    · exact fun h => ⟨compose st h.1,compose h.2 ts⟩
  simp only [root,eq]

theorem idempotent (F : Digraph (Fin n)) (s : Fin n) : root F (root F s) = root F s :=
  same (paths F s).2 (paths F s).1

def inside (G : Digraph (Fin n)) (B : Finset (Edge n)) :=
  B.filter fun e => root (keep G B) e.1 = root (keep G B) e.2

theorem internal {G : Digraph (Fin n)} {B : Finset (Edge n)} {s t : Fin n}
    (go : Goes (keep G B) s t) (back : Goes (keep G B) t s) :
    Goes (keep G (inside G B)) s t := by
  obtain ⟨w⟩ := go
  induction w with
  | refl => exact ⟨.refl _⟩
  | @cons s v t arc rest ih =>
    have first : Goes (keep G B) s v := ⟨.cons arc (.refl _)⟩
    have eq := same first (compose ⟨rest⟩ back)
    obtain ⟨tail⟩ := ih (compose back first)
    exact ⟨.cons ⟨arc.1,Finset.mem_filter.mpr ⟨arc.2,eq⟩⟩ tail⟩

theorem compress (G : Digraph (Fin n)) (B : Finset (Edge n)) :
    let r := root (keep G B)
    ∃ C ⊆ inside G B, C.card ≤ 2*(Finset.univ.filter fun s => s ≠ r s).card ∧
      Covers G (inside G B) C := by
  let F := keep G B
  exact TwoProtectedForests.two G (inside G B) (root F) (idempotent F)
    (fun _ _ e => (Finset.mem_filter.mp e.2).2)
    (fun s => ⟨internal (paths F s).1 (paths F s).2,internal (paths F s).2 (paths F s).1⟩)

end
end DirectedFlowCutGap.ForbiddenComponents
