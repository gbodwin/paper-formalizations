import Cost.Power
namespace Directed.Serial
open Finset Maker Adaptive Difference
variable {V : Type} [Fintype V] [LinearOrder V] {G : V → V → Prop} [DecidableRel G]
    {P : Finset (Pair V)} {U : Finset V} {w : Family V} {B : ℚ} {K n : ℕ}

def ticks (K : ℕ) (x : ℚ) := ⌊x*K⌋₊

theorem exact_ticks {x : ℚ} (g : Whole K x) (p : 0 ≤ x) : (ticks K x:ℚ) = x*K := by
  obtain ⟨i,h⟩ := g
  have u : 0 ≤ i := by exact_mod_cast (h ▸ (by positivity : 0 ≤ x*(K:ℚ)) : (0:ℚ) ≤ i)
  have e : x*K = (i.toNat:ℚ) := by rw [h,← Int.cast_natCast,Int.toNat_of_nonneg u]
  unfold ticks
  rw [e,Nat.floor_natCast]

def cells (P : Finset (Pair V)) (U : Finset V) (x : Pair V → V → ℕ) :=
  ∑ j ∈ P, ∑ i ∈ U, x j i

def table (K : ℕ) (w : Family V) := fun j i => ticks K (w j i)

omit [LinearOrder V] [DecidableRel G] in
theorem count (s : Stable G K P U w B) (h : K ≤ Fintype.card V) :
    (cells P U (table K w):ℝ) = W P U (real w) * K ∧
      cells P U (table K w) ≤ Fintype.card V^4 := by
  have e : (cells P U (table K w):ℝ) = W P U (real w)*K := by
    unfold cells W
    rw [sum_mul,Nat.cast_sum]
    apply sum_congr rfl
    intro j hj
    rw [sum_mul,Nat.cast_sum]
    apply sum_congr rfl
    intro i hi
    have nn : 0 ≤ w j i := (Rat.cast_nonneg (K:=ℝ)).mp (s.valid.nn ⟨j,hj⟩ i)
    have q := congrArg (fun t : ℚ => (t:ℝ)) (exact_ticks (s.entry j hj i hi) nn)
    simpa [table,real,lift] using q
  refine ⟨e,(Nat.cast_le (α:=ℝ)).mp ?_⟩
  rw [e,Nat.cast_pow,pow_succ]
  exact mul_le_mul s.small (Nat.cast_le.mpr h) (by positivity) (by positivity)

def vote (n : ℕ) (P : Finset (Pair V)) (U : Finset V) (x y : Pair V → V → ℕ) :=
  check n (cells P U x) (cells P U y)

omit [LinearOrder V] [DecidableRel G] in
theorem vote_eq {z : Family V} {D : ℚ} (s : Stable G K P U w B)
    (q : Stable G K P U z D) (hk : 0 < K) (h : K ≤ Fintype.card V) :
    let n := Fintype.card V
    let r := vote n P U (table K w) (table K z)
    r.1 = logarithmic n (weight P U w) (weight P U z) ∧ r.2 ≤ gateCost n := by
  intro n r
  have hn := hk.trans_le h
  obtain ⟨e,c⟩ := check_spec (a:=cells P U (table K w)) hn (count q h).2
  refine ⟨?_,c⟩
  have nn : 0 ≤ weight P U w := (Rat.cast_nonneg (K:=ℝ)).mp (by rw [weight_cast]; exact W_nn s.valid)
  have mm : 0 ≤ weight P U z := (Rat.cast_nonneg (K:=ℝ)).mp (by rw [weight_cast]; exact W_nn q.valid)
  apply Bool.eq_iff_iff.mpr
  rw [show r = check n _ _ from rfl,e,← log_spec hn,(count s h).1,(count q h).1,
    logarithmic_spec hn _ _ nn mm,weight_cast,weight_cast,← mul_assoc]
  exact mul_lt_mul_iff_left₀ (by positivity : (0:ℝ) < K)
end Directed.Serial
