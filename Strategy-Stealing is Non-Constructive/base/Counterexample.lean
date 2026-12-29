import Six


namespace Steal

/-- A permutation must carry both players' objectives across the swap
    for this simulation. It need not have order two. -/
structure Exchange {X : Type} (R B : Goal X) where
  p : X → X
  q : X → X
  left : ∀ i, q (p i) = i
  right : ∀ i, p (q i) = i
  rb : ∀ A, R A ↔ B (fun x => A (q x))
  br : ∀ A, B A ↔ R (fun x => A (q x))

variable {X : Type} {R B : Goal X} {A C : Hand X} {t : Bool}
theorem transportSwap (e : Exchange R B) (h : Force B R t A C) :
    Force R B t (fun x => A (e.q x)) (fun x => C (e.q x)) := by
  have move (S : Hand X) (i : X) :
      (fun x => put S i (e.q x)) = put (fun x => S (e.q x)) (e.p i) := by
    funext x
    have m : e.q x = i ↔ x = e.p i := by
      constructor
      · intro g; rw [← g,e.right]
      · intro g; rw [g,e.left]
    simp [put,m]
  induction h with
  | done a n => exact .done ((e.br _).mp a) (fun h => n ((e.rb _).mpr h))
  | @play A C i n f _ ih =>
    rw [move] at ih
    exact .play (fun g => n ((e.rb _).mpr g)) (by simp only [Free,e.left]; exact f) ih
  | @wait A C n live _ ih =>
    obtain ⟨i,f⟩ := live
    refine .wait (fun g => n ((e.rb _).mpr g)) ⟨e.p i,by simp only [Free,e.left]; exact f⟩ ?_
    intro j g
    have l := ih (e.q j) g
    rw [move,e.right] at l
    exact l

theorem corrected13 (u : Up R) (e : Exchange R B) : ¬ Force B R false nil nil :=
  fun h => cannotBoth u h nil (fun _ a => a) (.inl (transportSwap e h))

theorem repairedDrawFree (xs : List X) (c : Covers xs) (u : Up R) (v : Up B)
    (e : Exchange R B) (d : DrawFree R B) (start : ¬ B nil) :
    Force R B true nil nil :=
  (noDraw xs c u v d start).resolve_right (corrected13 u e)

/-- On dual goals, exchange in the other direction follows by complementation. -/
theorem dualExchange (d : Dual R B) (q : X → X)
    (f : ∀ A, R A ↔ B (fun x => A (q x))) (A : Hand X) :
    B A ↔ R (fun x => A (q x)) := by
  rw [d.rev A,d (fun x => A (q x)),f]

end Steal
namespace Steal.Six
theorem up : Up A.wins := by
  rintro S T sub ⟨Y,u,z⟩
  exact ⟨Y,fun i m => sub i (u i m),z⟩
theorem noExchange : ¬ Nonempty (Exchange A.wins B.wins) :=
  fun ⟨e⟩ => corrected13 up e secondWins

theorem witness :
    (∀ x, p (p (p x)) = x) ∧
    (∀ S, A.accept S ↔ B.accept (image S)) ∧
    (¬ A.wins nil ∧ ¬ B.wins nil) ∧
    DrawFree A.wins B.wins ∧
    Force B.wins A.wins false nil nil ∧ ¬ Force A.wins B.wins true nil nil := by
  refine ⟨cycle,isomorphic,?_,drawFree,secondWins,incompatible secondWins⟩
  rw [A,B,reaches,reaches,secondList]
  have z (L : List (List V)) (ne : [] ∉ L) : ¬ covers L nil := by
    rintro ⟨_|⟨i,is⟩,m,h⟩
    · exact ne m
    · exact h i (by simp)
  exact ⟨z _ (by decide), z _ (by decide)⟩
end Steal.Six
