import Restoration.Distance

/-! FaultReduce, Algorithm 1. Matchers expose a deficient set on failure.
The polynomial implementation of that interface is cited on page 16. -/

namespace Restoration

open Finset

variable {V E : Type} [DecidableEq E] {G : Graph V E} {F D A : Finset E}
variable {x y : V} {d : ℝ} {N M : E → Finset E}

/-- A matching subroutine may choose any deficient subset. -/
structure Matcher (E : Type) [DecidableEq E] where
  query : Finset E → (E → Finset E) → Option (Finset E)
  yes : ∀ ⦃D N⦄, query D N = none → Saturates D N
  no : ∀ ⦃D N A⦄, query D N = some A → A ⊆ D ∧ (A.biUnion N).card < A.card

/-- The interface is consistent, by finite Hall. This existence proof
is separate from the runtime contract for a primal-dual implementation. -/
theorem matcher_exists (E : Type) [DecidableEq E] : Nonempty (Matcher E) := by
  classical
  have h : ∀ (D : Finset E) (N : E → Finset E), ∃ r : Option (Finset E),
      (r = none → Saturates D N) ∧ ∀ A, r = some A → A ⊆ D ∧ (A.biUnion N).card < A.card := by
    intro D N
    by_cases he : Expands D N
    · exact ⟨none, fun _ => (hall_iff D N).mp he, by simp⟩
    unfold Expands at he
    push Not at he
    obtain ⟨A, ha, hc⟩ := he
    exact ⟨some A, by simp, by simpa using And.intro ha hc⟩
  choose r hr using h
  exact ⟨⟨r, fun D N => (hr D N).1, fun D N A => (hr D N).2 A⟩⟩

variable (solver : Matcher E)

/-- A single round. The two auxiliary matrices are never modified. -/
def roundStep (L R : E → Finset E) (D : Finset E) : Option (Finset E) :=
  match solver.query D L, solver.query D R with
  | some A, _ => some (swapSet D A L)
  | none, some B => some (swapSet D B R)
  | none, none => none

theorem round_spec (L R : E → Finset E) (D : Finset E) :
    match roundStep solver L R D with
    | none => Saturates D L ∧ Saturates D R
    | some T => T.card < D.card ∧ ∃ A, A ⊆ D ∧ (T = swapSet D A L ∨ T = swapSet D A R) := by
  unfold roundStep
  cases hl : solver.query D L with
  | some A =>
    obtain ⟨ha, hn⟩ := solver.no hl
    exact ⟨swapSet_shrinks ha hn, A, ha, .inl rfl⟩
  | none =>
    cases hr : solver.query D R with
    | some B =>
      obtain ⟨hb, hn⟩ := solver.no hr
      exact ⟨swapSet_shrinks hb hn, B, hb, .inr rfl⟩
    | none => exact ⟨solver.yes hl, solver.yes hr⟩

/-- Second component counts rounds, including the last successful round. -/
def reduceLoop (L R : E → Finset E) (D : Finset E) : ℕ → Finset E × ℕ
  | 0 => (D, 0)
  | n+1 =>
    match roundStep solver L R D with
    | none => (D, 1)
    | some T =>
      let out := reduceLoop L R T n
      (out.1, out.2 + 1)

theorem reduceLoop_spec (L R : E → Finset E) (I : Finset E → Prop)
    (step : ∀ D, I D → ∀ A, A ⊆ D → I (swapSet D A L) ∧ I (swapSet D A R))
    (fuel : ℕ) (h : D.card < fuel) (hi : I D) :
    let out := reduceLoop solver L R D fuel
    I out.1 ∧ Saturates out.1 L ∧ Saturates out.1 R ∧ 1 ≤ out.2 ∧ out.2 ≤ D.card + 1 := by
  induction fuel generalizing D with
  | zero => omega
  | succ n ih =>
    have hs := round_spec solver L R D
    rw [reduceLoop]
    cases he : roundStep solver L R D with
    | none =>
      rw [he] at hs
      exact ⟨hi, hs.1, hs.2, le_rfl, Nat.succ_le_succ (Nat.zero_le _)⟩
    | some T =>
      rw [he] at hs
      obtain ⟨lt, A, hA, alt⟩ := hs
      have ht : I T := by
        rcases alt with rfl | rfl
        · exact (step D hi A hA).1
        · exact (step D hi A hA).2
      obtain ⟨ho, hl, hr, _, hc⟩ := ih (D := T) (by omega) ht
      exact ⟨ho, hl, hr, Nat.succ_pos _, Nat.succ_le_succ (hc.trans lt)⟩

/-- Only rows in the initial fault set are read. -/
theorem swapSet_congr (ha : A ⊆ F) (h : ∀ e ∈ F, N e = M e) :
    swapSet D A N = swapSet D A M := by
  unfold swapSet
  rw [biUnion_congr rfl (fun e he => h e (ha he))]

omit [DecidableEq E] in
theorem Saturates.congr (hd : D ⊆ F) (h : ∀ e ∈ F, N e = M e) (s : Saturates D N) :
    Saturates D M := by
  obtain ⟨f, inj, hf⟩ := s
  exact ⟨f, inj, fun e => by rw [← h _ (hd e.property)]; exact hf e⟩

theorem certificates (hf : Bound G F x y d)
    (L R : E → Finset E)
    (hl : ∀ e ∈ F, L e = neighbors G F x y d e)
    (hr : ∀ e ∈ F, R e = neighbors G F y x d e) :
    let out := reduceLoop solver L R F (F.card + 1)
    out.1 ⊆ F ∧ Bound G out.1 x y d ∧
      Saturates out.1 (neighbors G F x y d) ∧ Saturates out.1 (neighbors G F y x d) ∧
      1 ≤ out.2 ∧ out.2 ≤ F.card + 1 := by
  let I := fun S => S ⊆ F ∧ Bound G S x y d
  have hstep : ∀ S, I S → ∀ A, A ⊆ S → I (swapSet S A L) ∧ I (swapSet S A R) := by
    intro S hs A hA
    have ha : A ⊆ F := Subset.trans hA hs.1
    rw [swapSet_congr ha hl, swapSet_congr ha hr]
    exact ⟨⟨swapSet_sub hs.1 (neighbors_sub _ _ _ _ _), lemma20 hf hs.2 A⟩,
        ⟨swapSet_sub hs.1 (neighbors_sub _ _ _ _ _), (lemma20 hf.rev hs.2.rev A).rev⟩⟩
  obtain ⟨hs, sl, sr, n⟩ := reduceLoop_spec solver L R I hstep (F.card+1)
    (Nat.lt_succ_self F.card) ⟨Subset.rfl, hf⟩
  exact ⟨hs.1, hs.2, sl.congr hs.1 hl, sr.congr hs.1 hr, n⟩

noncomputable def faultReduce (H : Distances G F) (K : Distances G ∅) (x y : V) (d : ℝ) :=
  reduceLoop solver (testRow H K x y d) (testRow H K y x d) F (F.card + 1)

/-- Lemma 24. Path feasibility follows from the output subset inclusion.
Saturation produces an injective assignment in both orientations. -/
theorem lemma24 (H : Distances G F) (K : Distances G ∅) (hf : Bound G F x y d) :
    let out := faultReduce solver H K x y d
    out.1 ⊆ F ∧ Bound G out.1 x y d ∧
      Saturates out.1 (neighbors G F x y d) ∧ Saturates out.1 (neighbors G F y x d) ∧
      1 ≤ out.2 ∧ out.2 ≤ F.card + 1 :=
  certificates solver hf _ _ (fun _ he => testRow_eq H K he) (fun _ he => testRow_eq H K he)

end Restoration
