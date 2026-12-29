import LinkSchemes
namespace GraphRegularity.Gate.Trial.Handoff
open Machine Addr Cost
variable {n r w j k κ U : ℕ} {τ ε : ℚ} {A : MatrixQ n} {g : Fin n → Fin n → Bool}
namespace Model

structure Params where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  hb : 0 < b
  hc : 0 < c
  hd : 0 < d
namespace Params
def K (p : Params) : ℚ := p.a / (p.b:ℚ)
def eps (p : Params) : ℚ := p.c / (p.d:ℚ)
def row (p : Params) : DistQ 4 := ![p.a,p.b,p.c,p.d]
def top (p : Params) (t : ℕ) := t*p.a*p.d
def base (p : Params) := p.b*p.c
def ratio (p : Params) (t : ℕ) : ℚ := (↑(p.top t) + ↑p.base - 1) / ↑p.base
theorem basePos (p : Params) : 0 < p.base := Nat.mul_pos p.hb p.hc
theorem epsPos (p : Params) : 0 < (p.eps:ℝ) := by
  have := p.hc
  have := p.hd
  unfold eps
  positivity
theorem positive (p : Params) (t : ℕ) : 0 ≤ p.ratio t := by
  have h : (1:ℚ) ≤ p.base := by exact_mod_cast p.basePos
  exact div_nonneg (by linarith [(Nat.cast_nonneg (α:=ℚ) (p.top t))]) (by positivity)
end Params
theorem ceilFloor (x y : ℕ) (hy : 0 < y) :
    ⌊((x:ℚ)+y-1)/y⌋₊ = ⌈(x:ℝ)/y⌉₊ := by
  have u : (1:ℚ) ≤ y := by exact_mod_cast hy
  have z : 0 ≤ ((x:ℚ)+y-1)/y := div_nonneg (by linarith [(Nat.cast_nonneg (α:=ℚ) x)]) (by positivity)
  suffices h : ∀ k : ℕ, k ≤ ⌊((x:ℚ)+y-1)/y⌋₊ ↔ k ≤ ⌈(x:ℝ)/y⌉₊ from
    le_antisymm ((h _).mp le_rfl) ((h _).mpr le_rfl)
  rintro (_|k)
  · simp
  · rw [Nat.le_floor_iff z,Nat.succ_le_iff,Nat.lt_ceil,le_div_iff₀ (by positivity),lt_div_iff₀ (by positivity)]
    push_cast
    rw [add_mul,one_mul]
    have a : (k:ℚ)*y+y ≤ x+y-1 ↔ (k:ℚ)*y+1 ≤ x := by constructor <;> intro <;> linarith
    rw [a]
    exact_mod_cast (Nat.succ_le_iff : k*y+1 ≤ x ↔ k*y < x)
def multiplier (n r : ℕ) := 4*r*Nat.clog 2 n
def cells (p : Params) (n r : ℕ) := 1+⌊p.ratio (multiplier n r)⌋₊
theorem exactGrid (p : Params) (n r : ℕ) :
    cells p n r = Dynamic.grid r n p.K p.eps := by
  rw [cells,Params.ratio,ceilFloor _ _ p.basePos,Dynamic.grid]
  congr 2
  simp only [Params.K,Params.eps,Params.top,Params.base,multiplier,Rat.cast_div,Rat.cast_natCast,
    Nat.cast_mul,Nat.cast_ofNat]
  have := p.hb
  have := p.hc
  have := p.hd
  field_simp
end Model
end GraphRegularity.Gate.Trial.Handoff
