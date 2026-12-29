import LinkProgram
namespace GraphRegularity.Gate.Trial.Handoff
open Machine Addr Cost
variable {n r w j k κ U : ℕ} {τ ε : ℚ} {A : MatrixQ n} {g : Fin n → Fin n → Bool}
open Algorithmic Algorithmic.Arithmetic
def Limited (e : ℕ) : Option (Machine.Record n) → Prop
  | none => 2^n ≤ (2:ℕ)^e
  | some R => R.len ≤ n ∧ Join.cap n (divisions n R.len) R.len ≤ 2^e * (2*(n+1)^2)
theorem joinBound {c q : ℕ} (n : ℕ) (hr : 0 < r) (hc : r ≤ c*q^2) :
    Join.cap n (divisions n r) r ≤ 2^(Fast.exponent c q)*(2*(n+1)^2) := by
  let h := Nat.clog 2 n
  have u : divisions n r + 1 ≤ 2*r*(h+1) := by
    unfold divisions h
    rw [Nat.mul_add _ _ 1,Nat.mul_one]
    omega
  have h₁ := Learn.growth (show 0 < 2*r by omega) (2*r) h
  have h₂ := Learn.clog_bound n
  have h₃ := (Nat.pow_le_pow_left u (2*r)).trans
    (h₁.trans (Nat.mul_le_mul (Fast.exponential hc) h₂))
  exact (Nat.mul_le_mul_left _ h₃).trans_eq (by ring)
theorem limited [NeZero n] {v : Option (Algorithmic.Output (Fin n))} {c q : ℕ}
    {R : Option (Machine.Record n)} (length : ∀ a, R = some a → a.len ≤ n)
    (fit : TableRun.Fits v (R.map Machine.data)) (cap : Fast.Cap v c q) :
    Limited (Fast.exponent c q) R := by
  cases v with
  | none =>
    cases R with
    | some _ => contradiction
    | none =>
      have le : n < c*q^2 := by simpa using cap.1
      have ce : c*q^2 ≤ Fast.exponent c q := by
        unfold Fast.exponent
        rw [Nat.mul_add _ (1+_) _,Nat.mul_add _ 1 _,Nat.mul_one]
        omega
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (le.le.trans ce)
  | some v =>
    cases R with
    | none => contradiction
    | some R =>
      obtain ⟨u,_,eq⟩ := fit
      have h : R.len=v.len := congrArg TableRun.Data.len eq
      exact ⟨length R rfl,joinBound n (h.symm ▸ cap.1) (h.symm ▸ cap.2.1)⟩
theorem length [NeZero n] (g : Fin n → Fin n → Bool) (ε : ℚ) (q : OracleQ n) (κ U : ℕ)
    (R : Machine.Record n) (h : chosen g ε q κ U = some R) : R.len ≤ n :=
  Nat.lt_succ_iff.mp (safe (A:=graphQ g) (τ:=threshold (graphQ g) ε κ) (q:=q) (κ:=κ) (U:=U)
    (r:=1) n h 0).2.1
end GraphRegularity.Gate.Trial.Handoff
