import PlayRun
import TableRunEnd
namespace GraphRegularity.Machine
open Algorithmic Quad
variable {n : ℕ}

@[noinline] def matrixArray (M : MatrixQ n) :=
  Vector.ofFn fun i => Vector.ofFn fun j => M (i,j)
def matrixView (a : Vector (Vector ℚ n) n) : MatrixQ n := fun p => a[p.1][p.2]
theorem store_eq (M : MatrixQ n) : matrixView (matrixArray M) = M := by
  funext p; simp [matrixArray,matrixView]

abbrev OracleQ (n : ℕ) := MatrixQ n → Cut (Fin n)
abbrev OracleR (n : ℕ) := Mat (Fin n) → Cut (Fin n)
def Match (q : OracleQ n) (Q : OracleR n) := ∀ M, q M = Q (pack M)

def read (M : MatrixQ n) (C : Cut (Fin n)) := ∑ p, if inside C p then M p else 0
theorem rect_read (M : MatrixQ n) (C : Cut (Fin n)) : (read M C:ℝ) = rect (pack M) C := by
  simp [read,rect,pack,apply_ite Rat.cast]

def weightsQ (z : DistQ n) := fun i => z i + uniform n i
theorem weights_eq (z : DistQ n) : pack (weightsQ z) = weights (pack z) := by
  funext i; simp [weightsQ,pack,weights,uniform,Learn.unif]

structure Prefix (n r : ℕ) where
  F : MatrixQ n
  mask : Fin r → Cut (Fin n)
  coef : Fin r → ℚ

def resid (A : MatrixQ n) (z : DistQ n) (F : MatrixQ n) :=
  let e := weightsQ z
  fun (p : Fin n × Fin n) => A p - e p.1*e p.2*F p

theorem resid_eq (A : MatrixQ n) (z : DistQ n) (F : MatrixQ n) :
    pack (resid A z F) = pack A - full (weights (pack z)) (pack F) := by
  rw [← weights_eq,resid]
  funext p; simp [full,pack]

@[noinline] def residBuf (A : MatrixQ n) (z : DistQ n) (F : MatrixQ n) :=
  let e := view (distArray (weightsQ z))
  matrixArray fun p => A p - e p.1*e p.2*F p

theorem residView (A : MatrixQ n) (z : DistQ n) (F : MatrixQ n) :
    matrixView (residBuf A z F) = resid A z F := by simp only [residBuf,view_eq,store_eq,resid]

def factorQ (τ v : ℚ) := if |v| ≤ 2*τ then 0 else (if 0 ≤ v then τ else -τ)/4

theorem factor_eq (τ v : ℚ) : (factorQ τ v:ℝ) =
    if |(v:ℝ)| ≤ 2*τ then 0 else (if 0 ≤ (v:ℝ) then (τ:ℝ) else -τ)/4 := by
  unfold factorQ
  split
  · rename_i h; rw [ite_eq_left (by exact_mod_cast h)]; simp
  · rename_i h
    rw [ite_eq_right (show ¬ |(v:ℝ)| ≤ 2*τ by exact_mod_cast h)]
    split <;> simp_all

variable (A : MatrixQ n) (τ : ℚ) (q : OracleQ n) (z : DistQ n)
def prefixQ : (r : ℕ) → Prefix n r
  | 0 => ⟨0,Fin.elim0,Fin.elim0⟩
  | r+1 =>
    let D := prefixQ r
    let R := matrixView (residBuf A z D.F)
    let C := q R
    let c := factorQ τ (read R C)
    ⟨matrixView (matrixArray (fun p => D.F p + if inside C p then c else 0)),Fin.snoc D.mask C,Fin.snoc D.coef c⟩

variable {q} {Q : OracleR n} [NeZero n]
theorem prefix_eq (hq : Match q Q) (hz : Learn.Prob (pack z)) (r : ℕ) :
    let t := trial (pack A) τ Q (pack z) r
    let D := prefixQ A τ q z r
    pack D.F = t.F ∧ D.mask = (show Fin r → Cut (Fin n) from t.mask) ∧
      pack D.coef = (show Fin r → ℝ from t.coef) := by
  induction r with
  | zero =>
    refine ⟨?_,funext (fun i => Fin.elim0 i),funext (fun i => Fin.elim0 i)⟩
    funext p; unfold Output.F; have : IsEmpty (Fin (trial (pack A) τ Q (pack z) 0).len) := Fin.isEmpty
    rw [Finset.sum_of_isEmpty]; simp [prefixQ,pack]
  | succ r ih =>
    obtain ⟨hf,hm,hc⟩ := ih
    let D := prefixQ A τ q z r
    let R := resid A z D.F
    let t := trial (pack A) τ Q (pack z) r
    have e : pack R = t.R (pack A) := by rw [resid_eq,hf]; rfl
    obtain ⟨g,h⟩ := trial_step (pack A) (τ:ℝ) Q hz r
    simp only [prefixQ,residView]
    refine ⟨?_,?_,?_⟩
    · funext p
      rw [Cost.extendF _ _ _ hz,store_eq]
      change ((D.F p + if inside (q R) p then factorQ τ (read R (q R)) else 0 : ℚ):ℝ) = _
      rw [Rat.cast_add,apply_ite Rat.cast,factor_eq,rect_read,hq R,e,Rat.cast_zero]
      exact congrArg (· + _) (congrFun hf p)
    · funext i
      induction i using Fin.lastCases with
      | cast j => rw [Fin.snoc_castSucc]; exact congrFun hm j
      | last => rw [Fin.snoc_last,hq,e]; exact g.symm
    · funext i
      unfold pack
      induction i using Fin.lastCases with
      | cast j => rw [Fin.snoc_castSucc]; exact congrFun hc j
      | last => rw [Fin.snoc_last,factor_eq,rect_read,hq,e]; exact h.symm

end GraphRegularity.Machine
