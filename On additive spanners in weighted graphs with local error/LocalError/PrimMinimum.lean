import LocalError.PrimTree

namespace LocalError.Prim
open SimpleGraph Finset Network Finish Ordered
variable {V : Type} [DecidableEq V] [Fintype V] {N : Network V} [DecidableRel N.G.Adj]
    {vs : List V} {w : Sym2 V → ℚ}

def build (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ) (x : V) :=
  grow G vs w (Fintype.card V - 1) {x}

def Minimum (N : Network V) (T : Edges V) :=
  N.Valid T ∧ N.Connected T ∧ ∀ H, N.Connected H → N.weight T ≤ N.weight H

theorem build_spec (hv : ∀ v, v ∈ vs) (hd : vs.Nodup) (hw : ∀ e, (w e : ℝ) = N.w e)
    (conn : ∀ x y, Nonempty (N.G.Walk x y)) (x : V) :
    let n := Fintype.card V
    let a := Prim.build N.G vs w x
    Minimum N a.1 ∧ a.1.card ≤ n-1 ∧ a.2 ≤ (n-1)*(2*n^2) := by
  have hl : vs.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hd,show vs.toFinset = univ by ext;simp [hv],card_univ]
  have hp := Fintype.card_pos_iff.mpr (show Nonempty V from ⟨x⟩)
  obtain ⟨vt,hi,hm,hc⟩ := grow_spec hv hw conn (Fintype.card V-1) {x}
    (singleton_nonempty _) (by rw [card_singleton];omega)
  have hi' : Inside N {x} ∅ := by
    intro u hu v hv'
    rw [mem_singleton.mp hu,mem_singleton.mp hv']
    exact ⟨.nil,by simp [Uses]⟩
  specialize hi ∅ hi'
  rw [empty_union] at hi
  refine ⟨⟨vt,hi,fun H h => hm H (fun y => ⟨x,mem_singleton_self _,h y x⟩)⟩,hc,?_⟩
  simpa only [build,hl] using scans N.G vs w (Fintype.card V-1) {x}
end LocalError.Prim
