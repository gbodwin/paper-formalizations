import TrialLength
namespace GraphRegularity.Gate.Trial
open Machine Addr Cost LearnRun
variable {α : Type} {n κ k r U s : ℕ} {A : MatrixQ n} {q : OracleQ n} {o : Weak.Port α}
variable {x : DistQ n} {τ : ℚ}
def lengthPass (o : Weak.Port α) := startLength ▷▷ (onePass o).search ▷▷ retire
def lengthTime (n k κ U : ℕ) :=
  let w := wd n k κ
  Box.join (startCost n w) (Box.join (Box.searchCost (Algorithmic.trials n) (passCost n k κ U)) (n*(w+1)))
theorem hasRoom (n k κ : ℕ) : n ≤ bits n k κ :=
  (WL.slate_room n k).hn.trans (large _ _ _)
theorem lengthT [NeZero n] (ho : port o q k κ U) (ha : WL.Sized k A) (ht : Bits k (τ:ℝ))
    (hr : r ≤ n^2) :
    let w := wd n k κ
    let j := 8*κ
    let d := (outer A τ q (order n) κ U r (Algorithmic.trials n) 0).1
    (lengthPass o).Runs (lengthTime n k κ U) (task w j r τ A) (endLength w j r τ A d) := by
  intro w j d
  have u := startLengthT (hasRoom n k κ) j r τ A
  obtain ⟨y,v⟩ := outerT ho ha ht hr (Algorithmic.trials n) (x:=0) (s:=0)
    (fun _ => ⟨0,le_rfl,by simp⟩) (by omega)
  exact u.seqT (v.seqT (retireT w j r τ A y d))
def endSeek (w j r : ℕ) (τ : ℚ) (A : MatrixQ n) : Option (Machine.Record n) → Won ⊕ Task
  | none => .inr (task w j r τ A)
  | some D => .inl (win w j τ A D)
theorem seekT [NeZero n] (ho : port o q k κ U) (ha : WL.Sized k A) (ht : Bits k (τ:ℝ))
    (t : ℕ) (hr : t+r ≤ n^2+1) :
    let w := wd n k κ
    let j := 8*κ
    (lengthPass o).search.Runs (Box.searchCost t (lengthTime n k κ U)) (t,task w j r τ A)
      (endSeek w j (t+r) τ A (seek A τ q (order n) κ U t r).1) := by
  intro w j
  induction t generalizing r with
  | zero => rw [zero_add];exact Box.startZero _ _
  | succ t ih =>
    have u := lengthT ho ha ht (r:=r) (by omega)
    dsimp only at u
    rw [Machine.seek,Nat.succ_add]
    cases e : (Machine.outer A τ q (order n) κ U r (Algorithmic.trials n) 0).1 with
    | some D => rw [e,endLength] at u; exact u.stop t
    | none => rw [e,endLength] at u; exact u.more (ih (r:=r+1) (by omega))
end GraphRegularity.Gate.Trial
