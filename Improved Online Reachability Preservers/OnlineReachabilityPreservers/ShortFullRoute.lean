import OnlineReachabilityPreservers.CrossingSplit
import OnlineReachabilityPreservers.SummitExternal

/-! A shortest return has only one possible obstructing first row.
For any other row through the start we may discard part of the route,
changing its start to an earlier point of that row if needed. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.ShortFull
open Finset Detour Detour.Ledger OnlineReachabilityPreservers.Span
local notation "Before" => SourceAudit.BeforeIn
variable {n p W h L : ℕ} {rows : Fin p → List (Fin n)} {i j c : Fin p} {x y z : Fin n}

private theorem suffix {a : List (Fin p)} (r : Route rows x y a) (m : j ∈ a) :
    ∃ u b, u ∈ rows j ∧ Route rows u y b ∧ (j :: b).Sublist a := by
  induction r with
  | nil => contradiction
  | @cons i v w t a step tail ih =>
    rcases List.mem_cons.mp m with eq | inTail
    · subst j
      exact ⟨w,a,step.2.1,tail,List.Sublist.refl _⟩
    obtain ⟨u,b,on,walk,part⟩ := ih inTail
    exact ⟨u,b,on,walk,part.cons _⟩

structure Back (rows : Fin p → List (Fin n)) (W h : ℕ)
    (i j : Fin p) (y x t : Fin n) (a : List (Fin p)) : Prop where
  start : ∀ z, Before rows j y z → Before rows j t z
  route : Route rows t x a
  clean : a.Nodup
  avoids : i ∉ a ∧ j ∉ a
  length : a.length ≤ h
  onRow : x ∈ rows i
  earlier : block rows W i x < block rows W i y

theorem turn (cross : Cross rows W i y h) :
    ∃ f : Finset (Fin p), f.card ≤ 1 ∧ ∀ j ∉ f, y ∈ rows j →
      ∃ x t a, Back rows W h i j y x t a := by
  classical
  have ex : ∃ d, Cross rows W i y d := ⟨h,cross⟩
  obtain ⟨x,a,r,nd,off,le,on,lt⟩ := Nat.find_spec ex
  have len := le.trans (Nat.find_min' ex cross)
  cases r with
  | nil => exact (lt_irrefl _ lt).elim
  | @cons g v w t b step tail =>
    refine ⟨{g},by simp,?_⟩
    intro j jm hit
    by_cases m : j ∈ b
    · obtain ⟨u,a,onJ,walk,sub⟩ := suffix tail m
      have simple := sub.nodup (List.nodup_cons.mp nd).2
      have skip : i ∉ j :: a := fun q => off (List.mem_cons_of_mem _ (sub.subset q))
      have notBefore : ¬Before rows j y u := by
        intro e
        have shorter : Cross rows W i y (j::a).length :=
          ⟨_,_,.cons e walk,simple,skip,le_rfl,on,lt⟩
        have := Nat.find_min' ex shorter
        have bound := sub.length_le
        rw [List.length_cons] at le
        omega
      have ord : (rows j).idxOf u ≤ (rows j).idxOf y :=
        le_of_not_gt fun e => notBefore ⟨hit,onJ,e⟩
      refine ⟨x,u,a,?_,walk,(List.nodup_cons.mp simple).2,
        ⟨fun q => skip (List.mem_cons_of_mem _ q),(List.nodup_cons.mp simple).1⟩,
        ?_,on,lt⟩
      · exact fun _ e => ⟨onJ,e.2.1,ord.trans_lt e.2.2⟩
      · have bound := sub.length_le
        simp only [List.length_cons] at bound len
        omega
    exact ⟨_,y,_,fun _ e => e,.cons step tail,nd,
      ⟨off,by simpa [m] using (show j ≠ g by simpa using jm)⟩,len,on,lt⟩

end OnlineReachabilityPreservers.ShortFull
