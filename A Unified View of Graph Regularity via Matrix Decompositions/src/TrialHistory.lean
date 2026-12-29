import TrialInstall
namespace GraphRegularity.Gate.Trial
open Machine Addr Cost LearnRun
variable {α β : Type} {n r : ℕ}
def hist (emit : α → List β) : {r : ℕ} → (Fin r → α) → List β
  | 0,_ => []
  | r+1,x => emit (x (Fin.last r)) ++ hist emit (fun i : Fin r => x i.castSucc)
theorem pushHist (emit : α → List β) (x : Fin r → α) (v : α) :
    hist emit (Fin.snoc x v) = emit v ++ hist emit x := by simp [hist]
theorem histLen {emit : α → List β} {k : ℕ} (h : ∀ a, (emit a).length=k) (x : Fin r → α) :
    (hist emit x).length = r*k := by
  induction r with
  | zero => simp [hist]
  | succ r ih => rw [hist,List.length_append,ih,h,Nat.succ_mul,add_comm]
def masks (D : Prefix n r) := hist reply D.mask
def coeffs (w : ℕ) (D : Prefix n r) := hist (record w) D.coef
theorem masksLen (D : Prefix n r) : (masks D).length=r*(n+1+(n+1)) :=
  histLen glen D.mask
theorem coeffsLen (w : ℕ) (D : Prefix n r) : (coeffs w D).length=r*(w+1) :=
  histLen (fun a => by simp [record]) D.coef
end GraphRegularity.Gate.Trial
