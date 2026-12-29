import LinkRates3
import LinkLimited
namespace GraphRegularity.Gate.Trial.Handoff
open Machine Addr Cost
variable {n r w j k κ U : ℕ} {τ ε : ℚ} {A : MatrixQ n} {g : Fin n → Fin n → Bool}
namespace Price
structure Case where
  n : ℕ
  k : ℕ
  κ : ℕ
  e : ℕ
  v : Option (Machine.Record n)
  h : Limited e v
def total (a : Case) := a.n+a.k+a.κ+2^a.e
def rank (a : Case) := a.v.elim 0 Machine.Record.len
def count (a : Case) := if a.v.isSome then 0 else a.n
theorem nG : Poly total Case.n := small _ (by intro p;unfold total;generalize (2:ℕ)^p.e = t;omega)
theorem kG : Poly total Case.k := small _ (by intro p;unfold total;generalize (2:ℕ)^p.e = t;omega)
theorem κG : Poly total Case.κ := small _ (by intro p;unfold total;generalize (2:ℕ)^p.e = t;omega)
theorem expG : Poly total (fun a => 2^a.e) := small _ (by intro p;unfold total;omega)
theorem rankG : Poly total rank := by
  apply small
  rintro ⟨n,k,κ,e,v,h⟩
  cases v with
  | none => exact Nat.zero_le _
  | some R => exact h.1.trans (by dsimp [total];generalize (2:ℕ)^e = t;omega)
theorem countG : Poly total count := by
  apply small
  intro a
  unfold count total
  generalize (2:ℕ)^a.e = t
  split <;> omega
theorem countExp : Poly total (fun a => 2^count a) := by
  apply small
  rintro ⟨n,k,κ,e,v,h⟩
  cases v with
  | none => exact Nat.le_trans (show 2^n ≤ (2:ℕ)^e from h) (by dsimp [total];omega)
  | some R => exact Nat.le_trans (show (2:ℕ)^0 ≤ 1 by decide) (by omega)
theorem joinG : Poly total (fun a => Join.cap a.n (divisions a.n (rank a)) (rank a)) := by
  obtain ⟨d,t⟩ := mul expG (mul (constant 2) (square (add nG (constant 1))))
  refine ⟨d,fun a => le_trans ?_ (t a)⟩
  rcases a with ⟨n,k,κ,e,v,h⟩
  cases v with
  | some R => exact h.2
  | none =>
    change Join.cap n (divisions n 0) 0 ≤ 2^e*(2*(n+1)^2)
    rw [Join.cap,mul_zero,pow_zero,mul_one]
    exact (Nat.le_self_pow (by decide : (2:ℕ)≠0) (n+1)).trans
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (Nat.le_mul_of_pos_left _ (by positivity)))
end Price
end GraphRegularity.Gate.Trial.Handoff
