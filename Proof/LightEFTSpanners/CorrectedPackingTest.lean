import LightEFTSpanners.CorrectedHostRun

/-! Executable tests for packing. Check acyclicity by removing one
edge at a time and testing whether its endpoints remain connected. -/
namespace LightEFTSpanners.Raw.Reference
open SimpleGraph LightSpanners Finset Hosts StoredReachability StoredForestHosts HostCounting
variable {n p : ℕ}

def forestTest (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :=
  decide (∀ a b, G.Adj a b → test (G.deleteEdges {s(a,b)}) a b ≠ true)

theorem forestTest_iff (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    forestTest G = true ↔ G.IsAcyclic := by
  rw [forestTest,decide_eq_true_eq,isAcyclic_iff_forall_isBridge]
  constructor
  · rintro h ⟨a,b⟩ he
    exact isBridge_iff.mpr fun hr => h a b he ((test_iff _ _ _).mpr hr)
  · intro h a b he hr
    exact isBridge_iff.mp (h (e:=s(a,b)) he) ((test_iff _ _ _).mp hr)

def inspect (G Q : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel Q.Adj]
    (F : Fin (p+1) → SimpleGraph (Fin n)) [∀ i, DecidableRel (F i).Adj] :=
  decide ((∀ i, (∀ a b, (F i).Adj a b → Q.Adj a b) ∧ forestTest (F i) = true) ∧
    (∀ a b, G.Adj a b → ¬ Q.Adj a b → ∀ i, test (F i) a b = true) ∧
    ∀ d, (hosts univ (fun i => (F i).edgeFinset) d).card ≤ 2)

def packingTest (xs : List (Row n)) (Z : Finset (Key n)) (es : Forests n (p+1)) :=
  inspect (ExecutableVoting.graph (keys xs)) (ExecutableVoting.graph Z)
    (fun i => ExecutableVoting.graph (StoredSample.edgeSet (es i)))

attribute [local instance] Classical.propDecidable

theorem inspect_iff (G Q : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel Q.Adj]
    (F : Fin (p+1) → SimpleGraph (Fin n)) [di : ∀ i, DecidableRel (F i).Adj] :
    inspect G Q F = true ↔ CorrectedVoting.Packing G Q F := by
  rw [inspect,decide_eq_true_eq]
  simp only [forestTest_iff,test_iff]
  constructor
  · rintro ⟨h,r,l⟩
    refine ⟨fun i => ⟨fun {a b} => (h i).1 a b,(h i).2⟩,r,?_⟩
    intro d
    apply le_trans _ (l d)
    apply card_le_card
    intro i hi
    simp only [hosts,mem_filter,mem_edgeFinset] at *
    exact hi
  · intro h
    refine ⟨fun i => ⟨fun _ _ e => (h.forest i).1 e,(h.forest i).2⟩,h.connects,?_⟩
    intro d
    apply le_trans _ (h.load d)
    apply card_le_card
    intro i hi
    simp only [hosts,mem_filter,mem_edgeFinset] at *
    exact hi

theorem packingTest_iff (xs : List (Row n)) (Z : Finset (Key n)) (es : Forests n (p+1)) :
    packingTest xs Z es = true ↔
      CorrectedVoting.Packing (graph xs) (edgeGraph Z) (family es) :=
  inspect_iff _ _ _

end LightEFTSpanners.Raw.Reference
