import ExactCheck

/-! Audit the literal shape of the checked graph. No extra edges are inserted. -/
namespace IndependentAudit.Convention27
open RestorableShortestPaths AppendixTree AppendixTree.Lower Comb

theorem no_shortcut {ds : List Nat} {σ χ : Nat} (i : Fin σ) (v : Vertex ds)
    (x : Fin χ) (hl : v.val.length < ds.sum) :
    ¬ (graph ds σ χ).adj (inside i v) (outside x) := by
  intro ha
  exact (Nat.ne_of_lt hl) (terminal_level ha)

def lastLeaf : Leaf [2] := .branch 1 .stop
def lastSpine : Vertex [2] :=
  ⟨[true], supported lastLeaf ⟨[false],rfl⟩⟩

theorem one_copy :
    let G := graph [2] 1 1
    let i : Fin 1 := 0
    let x : Fin 1 := 0
    G.adj (inside i (root lastLeaf)) (inside i lastSpine) ∧
      ¬ G.adj (inside i lastSpine) (outside x) ∧
      G.adj (inside i (tip lastLeaf)) (outside x) ∧
      failures lastLeaf = [] ∧ (toTarget i lastLeaf x).length = 3 := by
  intro G i x
  refine ⟨?_,no_shortcut i lastSpine x (by decide),?_,rfl,target_length ..⟩
  · exact ⟨rfl,Or.inl ⟨true,by simp [lastSpine]⟩⟩
  · change (tip lastLeaf).val.reverse ∈ terminals [2]
    rw [tip_val,List.reverse_reverse]
    exact terminal_iff.mpr ⟨lastLeaf,rfl⟩

end IndependentAudit.Convention27
