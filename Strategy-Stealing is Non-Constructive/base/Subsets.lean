import Evaluate
namespace Steal.Compute
open DFS
open Steal.Order (present)
variable {I J : Type} [DecidableEq I] [DecidableEq J]
abbrev Mask (I : Type) := List I × List I

def subsetRules (C : Circuit I J) : Rules (Mask I) Bool where
  stop s := if s.2.isEmpty then some (check C s.1) else none
  moves _ := [false,true]
  child s b := (if b then s.2.head?.toList ++ s.1 else s.1,s.2.tail)
  want _ := true
  flip := false
  size s := s.1.length + s.2.length + 2

def hit (C : Circuit I J) (A : List I) :=
  (solve (subsetRules C) A.length ([],A)).1
def allowed (C : Circuit I J) (A T : List I) :=
  ∃ Y, Sub (present A) Y ∧ Sub Y (present (T ++ A)) ∧ C.accept Y

omit [DecidableEq I] [DecidableEq J] in
theorem fork (C : Circuit I J) (A T : List I) (i : I) :
    allowed C A (i::T) ↔ allowed C A T ∨ allowed C (i::A) T := by
  unfold allowed Sub present
  simp only [List.mem_append,List.mem_cons]
  constructor
  · rintro ⟨Y,sub,mem,h⟩
    by_cases y : Y i
    · right; exact ⟨Y,by grind,by grind,h⟩
    · left; exact ⟨Y,sub,by grind,h⟩
  · rintro (⟨Y,sub,mem,h⟩|⟨Y,sub,mem,h⟩) <;> exact ⟨Y,by grind,by grind,h⟩

theorem hit_correct (C : Circuit I J) (A : List I) :
    hit C A = true ↔ C.wins (present A) := by
  have recm (T S : List I) :
      (solve (subsetRules C) T.length (S,T)).1 = true ↔ allowed C S T := by
    induction T generalizing S with
    | nil =>
      change check C S = true ↔ _
      rw [check_eq]
      constructor
      · intro h; exact ⟨_,fun _ a => a,fun _ a => a,h⟩
      · rintro ⟨Y,l,r,h⟩
        have e : present S = Y := by funext i; exact propext ⟨l i,r i⟩
        rwa [e]
    | cons i T ih =>
      rw [fork,← ih,← ih]
      let g := subsetRules C
      let f := fun b => solve g T.length (g.child (S,i::T) b)
      change (scan g (S,i::T) f [false,true]).1 = true ↔ _
      have e := (scan_iff g (S,i::T) f [false,true]).1
      apply e.trans
      have ht (b : Bool) : matchesChild g (S,i::T) (f b).1 = true ↔ (f b).1 = true := by
        simp [matchesChild,g,subsetRules]
      simp only [List.mem_cons,List.not_mem_nil,or_false,ht]
      constructor
      · rintro ⟨_|_,_,h⟩
        · exact .inl h
        · exact .inr h
      · rintro (h|h)
        · exact ⟨false,.inl rfl,h⟩
        · exact ⟨true,.inr rfl,h⟩
  unfold hit
  rw [recm]
  simp [allowed,Circuit.wins,Sub,present]

theorem subsetPath (C : Circuit I J) (A : List I) :
    Path (subsetRules C) ((A.length+1)*(A.length+7))
      (.visit ([],A),[]) (.ret (solve (subsetRules C) A.length ([],A)),[]) := by
  apply root
  suffices ∀ T S : List I, S.length + T.length ≤ A.length →
      Bounded (subsetRules C) (A.length+7) T.length (S,T) from this _ _ (by simp)
  intro T
  induction T with
  | nil => intro S h; simp [Bounded,subsetRules]; simp at h; omega
  | cons i T ih =>
    intro S h
    rw [List.length_cons] at h
    rw [List.length_cons,Bounded]
    refine ⟨by simp [subsetRules]; omega,?_⟩
    intro _ b _
    cases b
    · exact ih S (by omega)
    · exact ih (i::S) (by simp; omega)
end Steal.Compute
