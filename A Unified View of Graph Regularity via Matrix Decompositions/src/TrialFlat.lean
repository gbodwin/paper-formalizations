import TrialHistory
namespace GraphRegularity.Gate.Trial
open Machine Addr Cost LearnRun
variable {α : Type} {n κ k r U s : ℕ} {A : MatrixQ n} {q : OracleQ n} {o : Weak.Port α}
variable {x : DistQ n} {τ : ℚ}
theorem histEq {β : Type} (emit : α → List β) (x : Fin r → α) :
    hist emit x = ((List.finRange r).map x).reverse.flatMap emit := by
  induction r with
  | zero => simp [hist]
  | succ r ih =>
    rw [hist,ih,List.finRange_succ_last,List.map_append,List.reverse_append]
    simp [List.map_map,Function.comp_def]
def pairs (n : ℕ) := (List.finRange n).flatMap fun i => (List.finRange n).map fun j => (i,j)
theorem pairsLen (n : ℕ) : (pairs n).length = n*n := by
  have h (l : List (Fin n)) :
      (l.flatMap fun i => (List.finRange n).map fun j => (i,j)).length=l.length*n := by
    induction l with
    | nil => simp
    | cons _ _ ih => simp [ih,Nat.succ_mul,add_comm]
  rw [pairs,h,List.length_finRange]
theorem indexPair (p : Fin n × Fin n) : (finProdFinEquiv p).val = p.1.val*n+p.2.val := by
  simp [finProdFinEquiv,mul_comm,add_comm]
theorem pairsEq (n : ℕ) :
    (List.finRange (n*n)).map (finProdFinEquiv (m:=n) (n:=n)).symm = pairs n := by
  apply List.ext_getElem
  · simp [pairsLen]
  intro i h g
  have l : i < n*n := by simpa using h
  let p := (finProdFinEquiv (m:=n) (n:=n)).symm ⟨i,l⟩
  have a : At (pairs n) (p.1.val*n+p.2.val) p :=
    At.flat (fun x => (List.finRange n).map (fun y => (x,y))) (x:=p.1) (by simp [At])
      (by simp) (atRange (fun y => (p.1,y)) p.2)
  rw [←indexPair,show finProdFinEquiv p=⟨i,l⟩ from Equiv.apply_symm_apply _ _,At,
    List.getElem?_eq_getElem g] at a
  rw [List.getElem_map,Option.some.inj a,List.getElem_finRange]
  rfl
theorem exactCoeffs (w : ℕ) (A : MatrixQ n) :
    coeffs w (entries A).t = (Compact.matrix A).reverse.flatMap (record w) := by
  have h := congrArg (List.map A) (pairsEq n)
  rw [List.map_map] at h
  unfold coeffs
  change hist (record w) (A ∘ finProdFinEquiv.symm) = _
  rw [histEq,h]
  simp [pairs,List.map_flatMap,Compact.matrix,Addr.row,Function.comp_def]
end GraphRegularity.Gate.Trial
