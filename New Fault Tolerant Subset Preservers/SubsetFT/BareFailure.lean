import SubsetFT.ListLeftovers
namespace SubsetFT.Central
open Scale Review Select
variable {n L : Nat} {s t x y v : Fin n} {G : Rel n} {l k m : Hit.V n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A}

open Overlap
def sideTwo (v : V) : Nat := if v = 3 ∨ v = 4 then 5 else 0

theorem afterTwo {W : Cost 7 A} (pos : Positive edge W) (proj : projects edge wt W) :
    Pick (cut edge (.vertex 2)) W 0 4 [4] := by
  have check : Good (cut edge (.vertex 2)) sideTwo alt := by unfold Good cut live; decide
  have e : cut edge (.vertex 2) 0 4 := ⟨by decide,by decide,by decide⟩
  obtain ⟨l,a,r,best⟩ := existsPick (w:=W) (fun _ _ g => pos g.1) (singleArc e)
  obtain ⟨b,q,m⟩ := proj (cutSub _ _) r best
  obtain ⟨le,eq⟩ := tight check q
  have ub : b ≤ 5 := m.2 (singleArc e)
  have same : [4] = l := eq (by simp [sideTwo] at *; omega)
  rw [same]
  exact ⟨a,r,best⟩

/-- The same list belongs to the class for the FIRST heavy path via
fault 1. Fault 2 is an LCA on that very path, with successor 5. -/
theorem bareFailure :
    ∃ (B : Type) (_ : Zero B) (_ : Add B) (_ : LE B) (_ : Scale B) (W : Cost 7 B),
    Positive edge W ∧ MetricSymm edge W ∧ projects edge wt W ∧ Unique edge W ∧
    (∀ H, Sub H edge → Consistent (Pick H W)) ∧ Out edge (tree edge parent) W 0 ∧
    2*(branch edge W 0 parent 3).length ≤ (branch edge W 0 parent 2).length ∧
    (2 : V) ∈ first ∧ label 2 = 6 ∧ ([4] : List V).length ≤ 7/([0,4] : List V).length ∧
    Gives edge W 0 4 2 [4] ∧ LCA (Below edge W 0 parent) 2 4 (label 2) ∧
    Next (Below edge W 0 parent) 2 5 (label 2) ∧ ¬ Below edge W 0 parent 5 4 ∧
    Record edge W 0 parent [0,4] (fun x z => label x = z) 4 (label 2) [4] ∧
    ¬Unassigned edge W 0 parent label [0,4] 4 [4] := by
  obtain ⟨B,z,ad,le,sc,W,p,sy,proj,un,c⟩ := theorem11 graph.2.1
  obtain ⟨o,small,_,rec1,_,len⟩ := overlap p proj
  refine ⟨B,z,ad,le,sc,W,p,sy graph.1,proj,un,c,o,small,by decide,by decide,len,
    ⟨row 4,chosen p proj 4,afterTwo p proj,by decide⟩,?_,?_,?_,rec1,fun h => h 6 rec1⟩
  · rw [ancestors p proj]; unfold LCA; decide
  · rw [ancestors p proj]; unfold Next; decide
  · rw [ancestors p proj]; decide

end SubsetFT.Central
