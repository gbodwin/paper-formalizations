import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Discrete thresholds for the exact dyadic grid. All strips are zero based. -/
namespace PathDiscrepancy.Grid.Dyadic.Net

def rev : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d+1, i => (i%2)*2^d + rev d (i/2)

theorem small (d i : ℕ) : rev d i < 2^d := by
  induction d generalizing i with
  | zero => simp [rev]
  | succ d ih =>
    rw [rev,pow_succ]
    have h := ih (i/2)
    rcases (show i%2 = 0 ∨ i%2 = 1 by omega) with h0 | h1
    · rw [h0,zero_mul]; omega
    · rw [h1,one_mul]; omega

/-- Every interval of 2^t strips sees every high t-bit pattern.
The two strict inequalities suffice, including exact hits when u=0. -/
theorem near (u t s x : ℕ) (hx : x < 2^(u+t)) :
    ∃ i, s ≤ i ∧ i < s+2^t ∧ rev (u+t) i < x+2^u ∧ x < rev (u+t) i+2^u := by
  induction t generalizing s x with
  | zero =>
    have h := small u s
    simp only [Nat.add_zero] at hx ⊢
    exact ⟨s,le_rfl,by simp,by omega,by omega⟩
  | succ t ih =>
    rw [← Nat.add_assoc,pow_succ] at hx
    rw [← Nat.add_assoc,pow_succ]
    by_cases lo : x < 2^(u+t)
    · obtain ⟨j,hj,jl,a,b⟩ := ih ((s+1)/2) x lo
      refine ⟨2*j,by omega,by omega,?_⟩
      rw [rev,show 2*j%2 = 0 by omega,show 2*j/2=j by omega,zero_mul,zero_add]
      exact ⟨a,b⟩
    · obtain ⟨j,hj,jl,a,b⟩ := ih (s/2) (x-2^(u+t)) (by omega)
      refine ⟨2*j+1,by omega,by omega,?_⟩
      rw [rev,show (2*j+1)%2 = 1 by omega,show (2*j+1)/2=j by omega,one_mul]
      constructor <;> omega

theorem hit (d u t s x : ℕ) (eq : d = u+t) :
    ∃ i n : ℕ, s ≤ i ∧ i < s+2^t ∧ x ≤ n*2^d+rev d i ∧
      n*2^d+rev d i < x+(2*2^u-1) := by
  subst d
  let y := x+(2^u-1)
  have pos := Nat.two_pow_pos u
  have m := Nat.mod_lt y (Nat.two_pow_pos (u+t))
  obtain ⟨i,hi,il,l,r⟩ := near u t s _ m
  have decomp := Nat.div_add_mod y (2^(u+t))
  rw [Nat.mul_comm] at decomp
  refine ⟨i,y/2^(u+t),hi,il,?_⟩
  dsimp [y] at *
  constructor <;> omega

/-- The nearest-integer formula with shift (r + 1/2) / q for even q. -/
def rise (q r j : ℕ) := (q+j+q/2-(r+1))/q

theorem mono (q r : ℕ) {a b : ℕ} (ab : a ≤ b) : rise q r a ≤ rise q r b :=
  Nat.div_le_div_right (by omega)

theorem cut {q r a b n : ℕ} (hr : r < q)
    (lo : a+q/2 ≤ n*q+r) (hi : n*q+r < b+q/2) : rise q r a < rise q r b := by
  have pos : 0 < q := by omega
  have l : rise q r a < n+1 := by
    rw [rise,Nat.div_lt_iff_lt_mul pos,Nat.succ_mul]
    omega
  have h : n+1 ≤ rise q r b := by
    rw [rise,Nat.le_div_iff_mul_le pos,Nat.succ_mul]
    omega
  exact l.trans_le h

theorem narrow {d u t s z a b : ℕ} (eq : d = u+t) (len : 2^t ≤ z)
    (same : ∀ i, s ≤ i → i < s+z →
      rise (2^d) (rev d i) a = rise (2^d) (rev d i) b) :
    b < a+(2*2^u-1) := by
  by_contra bad
  obtain ⟨i,n,li,ri,l,r⟩ := hit d u t s (a+2^d/2) eq
  exact (cut (small d i) l (show n*2^d+rev d i < b+2^d/2 by omega)).ne
    (same i li (by omega))

end PathDiscrepancy.Grid.Dyadic.Net
