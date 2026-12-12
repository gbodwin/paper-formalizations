import OnlineReachabilityPreservers.FanPacking

/-! Disjointness at two different scales. The triangles are disjoint in
incidences, while the bridges at each triangle are disjoint in outside rows. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [LinearOrder I] [DecidableEq V] {rows : I → List V} {r e : ℕ}

def LoadedTriangle (rows : I → List V) (r : ℕ) (C : Finset (I × V)) : Prop :=
  ∃ i j k x y z, Before rows i x y ∧ Before rows j y z ∧ Before rows k z x ∧
    j ≠ k ∧ j < i ∧ k < i ∧ C = {(i,x),(i,y),(j,y),(j,z),(k,z),(k,x)} ∧
    ∃ g : Fin (r+1) → Bridge (Before rows) 5,
      (∀ l, (g l).river = i ∧ (g l).vertex 0 = x ∧ (g l).vertex (Fin.last 6) = y ∧
        (g l).arc (Fin.last 5) ∈ [j,k]) ∧
      ∀ l m, l ≠ m → ∀ u v, (g l).arc u = (g m).arc v → (g l).arc u ∈ [j,k]

def FewLoaded (rows : I → List V) (r e : ℕ) : Prop :=
  ¬ ∃ C : Fin (e+1) → Finset (I × V), (∀ l, LoadedTriangle rows r (C l)) ∧
    ∀ l m, l ≠ m → Disjoint (C l) (C m)

theorem FewLoaded.erase (few : FewLoaded rows r e) (ss : ∀ i, (rows i).Nodup) :
    ∃ E : Finset (I × V), E.card ≤ 6*e ∧ TrianglePackingBound (erasePieceIncidences rows E) r := by
  classical
  by_contra fail
  apply few
  refine greedy_rows 6 id (LoadedTriangle rows r) ?_ ?_ _ le_rfl
  · rintro C ⟨i,j,k,x,y,z,_,_,_,_,_,_,rfl,_⟩
    dsimp
    iterate 5 refine (card_insert_le ..).trans (Nat.succ_le_succ ?_)
    simp
  intro E small
  let kept := erasePieceIncidences rows E
  have lift {i x y} (s : Before kept i x y) : Before rows i x y :=
    listBefore_of_sublist (ss i) (erasePieceIncidences_sublist rows E i) s
  have bad : ¬ TrianglePackingBound kept r := fun good => fail ⟨E,small,good⟩
  unfold TrianglePackingBound at bad
  push Not at bad
  obtain ⟨i,x,y,a,s,path,nd,len,early,g,matchRows,dis⟩ := bad
  cases a with
  | nil => simp at len
  | cons j b =>
    cases b with
    | nil => simp at len
    | cons k c =>
      have empty : c = [] := by simpa using len
      subst c
      cases path with
      | @cons _ _ z _ _ first rest =>
        cases rest with
        | cons last stop =>
          cases stop
          let C : Finset (I × V) := {(i,x),(i,y),(j,y),(j,z),(k,z),(k,x)}
          refine ⟨C,⟨i,j,k,x,y,z,lift s,lift first,lift last,by simpa using nd,
            early j (by simp),early k (by simp),rfl,
            (fun l => (g l).mapVertices id Function.injective_id (fun _ _ _ m => lift m)),
            matchRows,dis⟩,disjoint_left.mpr ?_⟩
          intro u m
          simp only [id_eq,C,mem_insert,mem_singleton] at m
          rcases m with rfl|rfl|rfl|rfl|rfl|rfl
          · exact (mem_erasePieceIncidences.mp s.1).2
          · exact (mem_erasePieceIncidences.mp s.2.1).2
          · exact (mem_erasePieceIncidences.mp first.1).2
          · exact (mem_erasePieceIncidences.mp first.2.1).2
          · exact (mem_erasePieceIncidences.mp last.1).2
          · exact (mem_erasePieceIncidences.mp last.2.1).2

end OnlineReachabilityPreservers.Detour
