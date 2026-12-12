import OnlineReachabilityPreservers.FullSevenRetainedWalk
import OnlineReachabilityPreservers.HalfSixTerminalScore

/-! Choose minimum two-step landings, then separate their legs from active rows. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
local notation "Before" => SourceAudit.BeforeIn
open Finset
variable {I V : Type*} [DecidableEq V] {rows : I → List V}

/-- Return to P from x in two comparisons off P. -/
def SevenReturn (rows : I → List V) (P : I) (x y : V) (B C : I) : Prop :=
  y ∈ rows P ∧ P ≠ B ∧ P ≠ C ∧
    ∃ z, Before rows B x z ∧ Before rows C z y

/-- Pick the earliest reachable landing on the row, allowing the starting
point itself. The two chosen row labels will be used in the cut. -/
theorem exists_seven_landing (rows : I → List V) :
    ∃ (land : I → V → V) (first last : I → V → I), ∀ P x, x ∈ rows P →
      land P x ∈ rows P ∧
      (land P x = x ∨ SevenReturn rows P x (land P x) (first P x) (last P x)) ∧
      (rows P).idxOf (land P x) ≤ (rows P).idxOf x ∧
      ∀ y B C, SevenReturn rows P x y B C →
        (rows P).idxOf (land P x) ≤ (rows P).idxOf y := by
  classical
  suffices h : ∀ P x, ∃ y B C, x ∈ rows P →
      y ∈ rows P ∧ (y = x ∨ SevenReturn rows P x y B C) ∧
      (rows P).idxOf y ≤ (rows P).idxOf x ∧
      ∀ v a b, SevenReturn rows P x v a b → (rows P).idxOf y ≤ (rows P).idxOf v by
    choose y B C spec using h
    exact ⟨y,B,C,spec⟩
  intro P x
  by_cases on : x ∈ rows P
  · let T := (rows P).toFinset.filter fun y => y = x ∨ ∃ B C, SevenReturn rows P x y B C
    have start : x ∈ T := mem_filter.mpr ⟨List.mem_toFinset.mpr on,.inl rfl⟩
    obtain ⟨y,hy,least⟩ := exists_min_image T (rows P).idxOf ⟨_,start⟩
    obtain ⟨hit,case⟩ := mem_filter.mp hy
    have best (v a b) (h : SevenReturn rows P x v a b) :=
      least v (mem_filter.mpr ⟨List.mem_toFinset.mpr h.1,.inr ⟨a,b,h⟩⟩)
    rcases case with eq | ⟨B,C,ret⟩
    · exact ⟨y,P,P,fun _ => ⟨List.mem_toFinset.mp hit,.inl eq,least x start,best⟩⟩
    exact ⟨y,B,C,fun _ => ⟨List.mem_toFinset.mp hit,.inr ret,least x start,best⟩⟩
  exact ⟨x,P,P,fun h => (on h).elim⟩

/-- Two row cuts keep at least one twenty-fifth of the incidences. -/
theorem seven_two_cuts [Fintype I] [Fintype V] (rows : I → List V)
    (ss : ∀ i, (rows i).Nodup) (B C : I → V → I) :
    ∃ kept : I → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      (∑ i, (rows i).length) ≤ 25 * ∑ i, (kept i).length ∧
      ∀ P x R s, x ∈ kept P → s ∈ kept R →
        (P ≠ B P x → B P x ≠ R) ∧ (P ≠ C P x → C P x ≠ R) := by
  classical
  let U := pieceIncidences rows univ
  obtain ⟨T,tu,one,b⟩ := exists_fifth_equal_or_cut U Prod.fst (fun i => B i.1 i.2)
  obtain ⟨S,st,two,c⟩ := exists_fifth_equal_or_cut T Prod.fst (fun i => C i.1 i.2)
  let kept (P : I) := (rows P).filter fun x => decide ((P,x) ∈ S)
  have sub (i : I) : (kept i).Sublist (rows i) := List.filter_sublist
  have mem (i : I) (x : V) : x ∈ kept i ↔ (i,x) ∈ S := by
    simp only [kept,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨(mem_pieceIncidences.mp (tu (st h))).2,h⟩⟩
  refine ⟨kept,sub,?_,?_⟩
  · have eq : pieceIncidences kept univ = S := by
      ext ⟨i,x⟩
      simp [mem_pieceIncidences,mem]
    rw [← pieceIncidences_card ss, ← pieceIncidences_card (fun i => (sub i).nodup (ss i)),eq]
    change U.card ≤ 25*S.card
    omega
  intro P x R s on alive
  have h := (mem P x).mp on
  have g := (mem R s).mp alive
  constructor
  · intro ne eq
    rcases b with same|apart
    · exact ne (same _ (st h))
    exact apart _ (st g) _ (st h) eq.symm
  · intro ne eq
    rcases c with same|apart
    · exact ne (same _ h)
    exact apart _ g _ h eq.symm

end OnlineReachabilityPreservers
