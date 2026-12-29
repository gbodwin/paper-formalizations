import SymRead
namespace GraphRegularity.Gate.Trial.Symmetric
open Machine Addr Cost LearnRun
variable {n b k w j κ U : ℕ} {τ ε a C : ℚ} {A F : MatrixQ n} {z : DistQ n}
variable {r s : ℕ} {q : OracleQ n} {D : Machine.Record n}
def Room (k : ℕ) (D : Machine.Record n) : Prop :=
  D.len ≤ n^2 ∧ WL.Sized (Expr.width 2 (WL.slate n k)) D.weights ∧
    ∀ i, Bits (k+4) (D.t.coef i:ℝ)
theorem atomBits (ht : Bits k (τ:ℝ)) (A : MatrixQ n) (q : OracleQ n) (z : DistQ n)
    (r : ℕ) (i : Fin r) : Bits (k+4) ((prefixQ A τ q z r).coef i:ℝ) := by
  induction r with
  | zero => exact Fin.elim0 i
  | succ r ih =>
    simp only [prefixQ]
    induction i using Fin.lastCases with
    | cast i => rw [Fin.snoc_castSucc];exact ih i
    | last => rw [Fin.snoc_last];exact WL.coeff_bits ht _
theorem outerSize [NeZero n] (ht : Bits k (τ:ℝ)) (hr : r ≤ n^2)
    (t : ℕ) {x : DistQ n} (hx : WL.Scores s x) (hs : s+t*n ≤ Algorithmic.trials n*n)
    (h : (Machine.outer A τ q (order n) κ U r t x).1 = some D) : Room k D := by
  induction t generalizing s x with
  | zero => simp [Machine.outer] at h
  | succ t ih =>
    rw [Nat.succ_mul] at hs
    simp only [Machine.outer,playView] at h
    split at h
    · cases Option.some.inj h
      have hz := (WL.play_bits (hx.bits le_rfl)).mono (WL.slate_ok (k:=k) (by omega))
      refine ⟨hr,?_,atomBits ht A q _ r⟩
      intro i
      have u := WL.weight_ok (WL.slate_room n k).hn hz i
      exact Expr.valBits u.1
    · simp only [stepView] at h
      exact ih (nextScores hx A q κ _) (by omega) h
theorem seekSize [NeZero n] (ht : Bits k (τ:ℝ)) (t r : ℕ) (hs : t+r ≤ n^2+1)
    (h : (Machine.seek A τ q (order n) κ U t r).1 = some D) : Room k D := by
  induction t generalizing r with
  | zero => simp [Machine.seek] at h
  | succ t ih =>
    rw [Machine.seek] at h
    split at h
    · rename_i R e
      cases Option.some.inj h
      exact outerSize (s:=0) ht (by omega) _ (fun _ => ⟨0,le_rfl,by simp⟩) (by omega) e
    · exact ih (r+1) (by omega) h
theorem fullSize [NeZero n] (q : OracleQ n) (κ U : ℕ) (ha : WL.Sized k A) (ht : Bits k (τ:ℝ)) :
    Room k (fullWord q κ U ha ht).1 := by
  simp only [fullWord,WL.Bill.exactOut]
  cases h : (Machine.seek A τ q (order n) κ U (n^2) 1).1 with
  | some D => exact seekSize ht _ _ le_rfl h
  | none => exact ⟨by simp [Machine.entries,pow_two],fun _ => WL.oneBit,fun _ => (ha _).mono (Nat.le_add_right _ _)⟩
theorem runway (n k κ : ℕ) :
    8*WL.slate n k+7 ≤ bits n k κ := by
  apply le_trans _ (reserve _ _ _)
  unfold budget WL.tailWidth WL.readWidth Expr.width
  omega
def limit (k r : ℕ) := r*(k+4+2+1)
theorem space {r : ℕ} (hr : r ≤ 2*n^2) : limit k r ≤ bits n k κ := by
  apply le_trans _ (runway _ _ _)
  apply le_trans (Nat.mul_le_mul_right _ hr)
  have h := (WL.slate_room n k).rows
  unfold listSize at h
  nlinarith [Nat.zero_le (n^2*k)]
theorem weightSpace (n k κ : ℕ) : Expr.width 2 (WL.slate n k) ≤ bits n k κ := by
  apply le_trans _ (runway _ _ _)
  unfold Expr.width
  omega
theorem coefSpace (n k κ : ℕ) : k+4+2 ≤ bits n k κ := by
  apply le_trans _ (runway _ _ _)
  have := (WL.slate_room n k).hk
  omega
end GraphRegularity.Gate.Trial.Symmetric
