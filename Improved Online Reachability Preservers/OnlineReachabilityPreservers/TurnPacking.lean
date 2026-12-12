import OnlineReachabilityPreservers.TurnCut

/-! Erase a maximal disjoint collection before making the two cuts. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [DecidableEq V] {rows kept : I → List V} {t e : ℕ}

theorem ExtendTurn.lift {rev : Bool} {i : I} {x y : V} (s : ExtendTurn kept t rev i x y)
    (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (kept i).Sublist (rows i)) :
    ExtendTurn rows t rev i x y := by
  intro F G hf hg
  obtain ⟨j,k,u,w,jk,ji,ki,a,b,c,d,xu,uw,wy⟩ := s F G hf hg
  exact ⟨j,k,u,w,jk,ji,ki,a,b,c,d,xu.lift ss sub,uw.lift ss sub,wy.lift ss sub⟩

theorem BothTurns.lift {i : I} {x y : V} (s : BothTurns kept t i x y)
    (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (kept i).Sublist (rows i)) :
    BothTurns rows t i x y := ⟨s.1.lift ss sub,s.2.lift ss sub⟩

/-- At each end of each of the three comparisons we can avoid any
specified t rows and t vertices when extending outwards. -/
def SixTurns [DecidableEq I] (rows : I → List V) (t : ℕ) (C : Finset (I × V)) : Prop :=
  ∃ i j k x y z, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    Before rows i x y ∧ Before rows j y z ∧ Before rows k z x ∧
    BothTurns rows t i x y ∧ BothTurns rows t j y z ∧ BothTurns rows t k z x ∧
    C = {(i,x),(i,y),(j,y),(j,z),(k,z),(k,x)}

def FewTurns [DecidableEq I] (rows : I → List V) (t e : ℕ) : Prop :=
  ¬ ∃ C : Fin (e+1) → Finset (I × V), (∀ l, SixTurns rows t (C l)) ∧
    ∀ l m, l ≠ m → Disjoint (C l) (C m)

variable [DecidableEq I]

theorem FewTurns.cover (few : FewTurns rows t e) :
    ∃ E : Finset (I × V), E.card ≤ 6*e ∧ ∀ C, SixTurns rows t C → ¬ Disjoint C E := by
  classical
  by_contra fail
  apply few
  refine greedy_rows 6 id (SixTurns rows t) ?_ ?_ _ le_rfl
  · rintro C ⟨i,j,k,x,y,z,_,_,_,_,_,_,_,_,_,rfl⟩
    dsimp
    iterate 5 refine (card_insert_le ..).trans (Nat.succ_le_succ ?_)
    simp
  intro E small
  by_contra miss
  exact fail ⟨E,small,fun C h d => miss ⟨C,h,d⟩⟩

theorem FewTurns.erase (few : FewTurns rows t e) (ss : ∀ i, (rows i).Nodup) :
    ∃ E : Finset (I × V), E.card ≤ 6*e ∧ ∀ C, ¬ SixTurns (erasePieceIncidences rows E) t C := by
  obtain ⟨E,size,block⟩ := few.cover
  have sub := erasePieceIncidences_sublist rows E
  refine ⟨E,size,?_⟩
  rintro C ⟨i,j,k,x,y,z,ij,ik,jk,a,b,c,first,second,third,rfl⟩
  apply block _ ⟨i,j,k,x,y,z,ij,ik,jk,listBefore_of_sublist (ss i) (sub i) a,
    listBefore_of_sublist (ss j) (sub j) b,listBefore_of_sublist (ss k) (sub k) c,
    first.lift ss sub,second.lift ss sub,third.lift ss sub,rfl⟩
  apply disjoint_left.mpr
  intro u m
  simp only [mem_insert,mem_singleton] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (mem_erasePieceIncidences.mp a.1).2
  · exact (mem_erasePieceIncidences.mp a.2.1).2
  · exact (mem_erasePieceIncidences.mp b.1).2
  · exact (mem_erasePieceIncidences.mp b.2.1).2
  · exact (mem_erasePieceIncidences.mp c.1).2
  · exact (mem_erasePieceIncidences.mp c.2.1).2

end OnlineReachabilityPreservers.Detour
