import TrialPass
namespace GraphRegularity.Gate.Trial
open Machine Addr Cost LearnRun
variable {α : Type} {n κ k r U s : ℕ} {A : MatrixQ n} {q : OracleQ n} {o : Weak.Port α}
variable {x : DistQ n} {τ : ℚ}
def endPass (w j r : ℕ) (τ : ℚ) (A : MatrixQ n) (y : DistQ n) :
    Option (Machine.Record n) → Won ⊕ Live
  | none => .inr (live w j r τ A y)
  | some D => .inl (win w j τ A D)
theorem outerT [NeZero n] (ho : port o q k κ U) (ha : WL.Sized k A) (ht : Bits k (τ:ℝ))
    (hr : r ≤ n^2) (t : ℕ) (hx : WL.Scores s x) (hs : s+t*n ≤ Algorithmic.trials n*n) :
    let w := wd n k κ
    let j := 8*κ
    ∃ y : DistQ n, (onePass o).search.Runs (Box.searchCost t (passCost n k κ U))
      (t,live w j r τ A x) (endPass w j r τ A y (outer A τ q (order n) κ U r t x).1) := by
  intro w j
  induction t generalizing s x with
  | zero => exact ⟨x,Box.startZero _ _⟩
  | succ t ih =>
    rw [Nat.succ_mul] at hs
    have u := passT ho ha ht hx (by omega) hr
    dsimp only at u
    let z := playQ x
    let D := prefixQ A τ q z r
    rw [Machine.outer,playView]
    by_cases h : accepted A τ q z D.F
    · have h' : accepted A τ q (playQ x) (prefixQ A τ q (playQ x) r).F = true := h
      rw [ite_eq_left h'] at u
      simp only [h',ite_true]
      exact ⟨x,u.stop t⟩
    · have h' : ¬ accepted A τ q (playQ x) (prefixQ A τ q (playQ x) r).F = true := h
      rw [ite_eq_right h'] at u
      simp only [ite_eq_right h',stepView]
      obtain ⟨y,v⟩ := ih (nextScores hx A q κ D.F) (by omega)
      exact ⟨y,u.more v⟩
end GraphRegularity.Gate.Trial
