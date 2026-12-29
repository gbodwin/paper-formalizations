import TrialFallback
namespace GraphRegularity.Gate.Trial
open Machine Addr Cost LearnRun
variable {α : Type} {n κ k r U s : ℕ} {A : MatrixQ n} {q : OracleQ n} {o : Weak.Port α}
variable {x : DistQ n} {τ : ℚ}
def finish : Box (Won ⊕ Task) Won where
  S := Won ⊕ fallback.S
  start
    | .inl v => .inl v
    | .inr t => .inr (fallback.start t)
  step
    | .inl _ => none
    | .inr s => (fallback.step s).map .inr
  out
    | .inl v => some v
    | .inr s => fallback.out s
theorem finishT (n b j : ℕ) (τ : ℚ) (A : MatrixQ n) (d : Option (Machine.Record n)) :
    let w := precision n b
    finish.Runs (singletonListCost n w) (endSeek w j (n^2+1) τ A d)
      (win w j τ A (d.getD (entries A))) := by
  intro w
  cases d with
  | some D =>
    exact ⟨Sum.inl (win w j τ A D),(Within.exactT (.refl _)).mono (Nat.zero_le _),rfl,rfl⟩
  | none =>
    obtain ⟨s,u,v,e⟩ := fallbackT n b j τ A
    have a := u.lift (g:=finish.step) Sum.inr (by intro i l p;simp only [finish,p,Option.map_some])
    exact ⟨_,a,by simp [finish,v],e⟩
def program (o : Weak.Port α) := searchList o ▷▷ finish
def time (n k κ U : ℕ) := Box.join (searchTime n k κ U) (singletonListCost n (wd n k κ))
theorem programT [NeZero n] (ho : port o q k κ U) (ha : WL.Sized k A) (ht : Bits k (τ:ℝ)) :
    let w := wd n k κ
    let j := 8*κ
    let d := (fullWord q κ U ha ht).1
    (program o).Runs (time n k κ U) (base w j τ A) (win w j τ A d) := by
  intro w j d
  let v := WL.wordSeek q κ U ha ht (n^2) 1 le_rfl
  have a := listT ho ha ht
  change (program o).Runs _ _ (win w j τ A (v.out.getD (entries A)))
  rw [v.exactOut]
  exact a.seqT (finishT n (bits n k κ) j τ A _)
end GraphRegularity.Gate.Trial
