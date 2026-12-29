import Moves
namespace Steal
variable {X : Type} {W V : Goal X} {A B : Hand X} {t : Bool}
def DrawFree (W V : Goal X) := ∀ A, W A ∨ V (fun i => ¬ A i)

theorem drawn_rev (h : DrawFree W V) : DrawFree V W := by
  intro A
  simpa using (h (fun i => ¬ A i)).symm

theorem noDraw (xs : List X) (cover : Covers xs) (w : Up W) (v : Up V)
    (d : DrawFree W V) (start : ¬ V B) :
    Force W V true A B ∨ Force V W false B A := by
  classical
  suffices ∀ n (ys : List X), ys.length ≤ n → ∀ (R S : Goal X), Up R → Up S →
      DrawFree R S → ∀ C D, ¬ S D → (∀ i, Free C D i → i ∈ ys) →
      Force R S true C D ∨ Force S R false D C from
    this _ xs (Nat.le_refl _) W V w v d A B start (fun i _ => cover i)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro ys le R S r u e C D b left
    by_cases a : R C
    · exact .inl (.done a b)
    have live : ∃ i, Free C D i := by
      apply Classical.byContradiction
      intro no
      apply b
      apply u _ ((e C).resolve_left a)
      intro i hi
      exact Classical.byContradiction fun nd => no ⟨i,hi,nd⟩
    apply Classical.or_iff_not_imp_left.mpr
    intro lose
    refine .wait a live ?_
    intro i f
    have lt := Nat.lt_of_lt_of_le (shorter ys (left i f)) le
    by_cases now : R (put C i)
    · exact False.elim (lose (.play b f (.done now b)))
    refine (ih _ lt _ (Nat.le_refl _) S R u r (drawn_rev e) _ _ now ?_).resolve_right
      (fun h => lose (.play b f h))
    intro j hj
    exact (List.mem_erase_of_ne (show j ≠ i from fun eq => hj.2 (.inl eq))).mpr
      (left j ⟨fun h => hj.2 (.inr h),hj.1⟩)

/-- Competing real and virtual strategies. Real play may terminate
    immediately even if opposite winning sets can be disjoint. -/
theorem cannotBoth (up : Up W) (h : Force V W t B A) :
    ∀ C, Sub C A → (Force W V false C B ∨ (t = false ∧ Force W V true C B)) → False := by
  induction h with
  | done victory _ =>
    rintro C _ (f|⟨_,f⟩) <;> exact f.clear victory
  | @play B A i no free _ ih =>
    rintro C sub (f|⟨absurdEq,_⟩)
    · cases f with
      | done win _ => exact no (up sub win)
      | wait _ _ next =>
        exact ih C sub (.inr ⟨rfl,next i ⟨free.1,fun x => free.2 (sub i x)⟩⟩)
    · contradiction
  | @wait B A no live _ ih =>
    obtain ⟨j,fj⟩ := live
    rintro C sub (f|⟨_,f⟩)
    · exact ih j fj C (fun x a => .inr (sub x a)) (.inl f)
    · cases f with
      | done win _ => exact no (up sub win)
      | @play _ _ i _ fi next =>
        by_cases ci : A i
        · refine ih j fj _ ?_ (.inl next)
          rintro x (rfl|a)
          · exact .inr ci
          · exact .inr (sub x a)
        · refine ih i ⟨ci,fi.2⟩ _ ?_ (.inl next)
          rintro x (eq|a)
          · exact .inl eq
          · exact .inr (sub x a)

theorem symmetricLive (xs : List X) (c : Covers xs) (u : Up W) (d : DrawFree W W)
    (empty : ¬ W nil) : ∃ x, Winning W x := by
  have p : Force W W true nil nil :=
    (noDraw xs c u u d empty).resolve_right
      (fun h => cannotBoth u h nil (fun _ x => x) (.inl h))
  cases p with
  | done a _ => contradiction
  | play _ _ h => exact ⟨_,h⟩
end Steal
