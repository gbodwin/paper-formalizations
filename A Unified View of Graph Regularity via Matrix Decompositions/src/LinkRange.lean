import LinkGrid
namespace GraphRegularity.Gate.Trial.Handoff
open Machine Addr Cost
variable {n r w j k κ U : ℕ} {τ ε : ℚ} {A : MatrixQ n} {g : Fin n → Fin n → Bool}
structure Legal (n w : ℕ) (y : DistQ n) : Prop where
  size : WL.Sized w y
  fit : ∀ i, Fits w (rep (y i))
  nn : ∀ i, 0 ≤ y i
theorem weightLegal {x : DistQ n} {s : ℕ} (hx : WL.Scores s x) (hs : s ≤ Algorithmic.trials n*n)
    (k κ : ℕ) : Legal n (wd n k κ) (weightsQ (playQ x)) := by
  have c := WL.slate_room n k
  have l := large n (WL.slate n k) (8*κ)
  have v := (WL.play_bits (hx.bits le_rfl)).mono ((WL.slate_ok (k:=k) hs).trans l)
  have t (i : Fin n) : Bits (Expr.width (adjOps n) (bits n k κ)) (weightsQ (playQ x) i:ℝ) := by
    have u := WL.weight_ok (c.hn.trans l) v i
    exact (Expr.valBits u.1).mono (by unfold Expr.width bits;gcongr;exact u.2.trans (by unfold adjOps;omega))
  refine ⟨fun i => (t i).mono (Nat.le_succ _),fun i => fits_bits (t i),?_⟩
  intro i
  exact add_nonneg (LearnRun.Pass.played hx i) (by unfold uniform;positivity)
structure Safe (w : ℕ) (R : Machine.Record n) : Prop where
  valid : Legal n w R.weights
variable {q : OracleQ n} {x : DistQ n} {s : ℕ} {R : Machine.Record n}
theorem tested [NeZero n] (t : ℕ) (hx : WL.Scores s x)
    (hs : s+t*n ≤ Algorithmic.trials n*n)
    (e : (Machine.outer A τ q (order n) κ U r t x).1 = some R) (k : ℕ) :
    R.len=r ∧ Safe (wd n k κ) R := by
  induction t generalizing x s with
  | zero => simp [Machine.outer] at e
  | succ t ih =>
    rw [Nat.succ_mul] at hs
    rw [Machine.outer,playView] at e
    dsimp only at e
    split at e
    · cases Option.some.inj e
      exact ⟨rfl,⟨weightLegal hx (by omega) k κ⟩⟩
    · simp only [stepView] at e
      exact ih (nextScores hx A q κ _) (by omega) e
theorem safe [NeZero n] (t : ℕ)
    (e : (Machine.seek A τ q (order n) κ U t r).1 = some R) (k : ℕ) :
    r ≤ R.len ∧ R.len < t+r ∧ Safe (wd n k κ) R := by
  induction t generalizing r with
  | zero => simp [Machine.seek] at e
  | succ t ih =>
    rw [Machine.seek] at e
    cases h : (Machine.outer A τ q (order n) κ U r (Algorithmic.trials n) 0).1 with
    | some d =>
      rw [h] at e
      cases Option.some.inj e
      obtain ⟨l,g⟩ := tested _ (s:=0) (x:=0) (fun _ => ⟨0,le_rfl,by simp⟩) (by omega) h k
      exact ⟨l.ge,by omega,g⟩
    | none =>
      rw [h] at e
      obtain ⟨l,g,u⟩ := ih (r:=r+1) e
      exact ⟨by omega,by omega,u⟩
end GraphRegularity.Gate.Trial.Handoff
