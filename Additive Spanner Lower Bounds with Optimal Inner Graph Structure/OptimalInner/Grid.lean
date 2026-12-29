import OptimalInner.Overlap
import Mathlib.Data.Nat.Find
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic

/-! Maximal alternating tracks in the finite three-dimensional grid. -/
namespace OptimalInner.Outer

variable {a r x y : ℤ} {p : Vertex} {k i j : ℕ}

def InBox (a r : ℤ) (p : Vertex) : Prop :=
  1 ≤ p.x ∧ p.x ≤ a ∧ 1 ≤ p.y ∧ p.y ≤ a ∧ 1 ≤ p.z ∧ p.z ≤ a*r

def Fits (a r x y : ℤ) (p : Vertex) (k : ℕ) :=
  InBox a r (track x y p (2*k))

noncomputable def pairs (a r x y : ℤ) (p : Vertex) : ℕ := by
  classical
  exact Nat.findGreatest (Fits a r x y p) a.toNat

theorem even_track (x y : ℤ) (p : Vertex) (k : ℕ) :
    track x y p (2*k) =
    ⟨p.side,p.x+k*x,p.y+k*y,p.z+k*(x^2+y^2)⟩ := by
  induction k with
  | zero => simp [track]
  | succ k ih =>
    rw [Nat.mul_succ,track_add,two,ih,Nat.cast_succ]
    dsimp
    congr 1 <;> ring

theorem step_mono (hr : 0 < r) (hx : allowed r x) (hy : allowed r y)
    (p : Vertex) (i j : ℕ) (hij : i ≤ j) :
    (track x y p i).x ≤ (track x y p j).x ∧
    (track x y p i).y ≤ (track x y p j).y ∧
    (track x y p i).z ≤ (track x y p j).z := by
  have xp : 0 < x := by linarith [hx.1]
  have yp : 0 < y := by linarith [hy.1]
  refine ⟨?_, ?_, (z_mono hr hx hy p).monotone hij⟩
  · apply monotone_nat_of_le_succ (f := fun t => (track x y p t).x) _ hij
    intro n
    rw [track,follow,advance,coord]
    split <;> dsimp <;> omega
  · apply monotone_nat_of_le_succ (f := fun t => (track x y p t).y) _ hij
    intro n
    rw [track,follow,advance,coord]
    split <;> dsimp <;> omega

theorem maximum (hp : InBox a r p) :
    Fits a r x y p (pairs a r x y p) := by
  classical
  unfold pairs
  exact Nat.findGreatest_spec (Nat.zero_le _) hp

theorem track_in_box (hr : 0 < r) (hx : allowed r x) (hy : allowed r y)
    (hp : InBox a r p) (hi : i ≤ 2*pairs a r x y p) : InBox a r (track x y p i) := by
  obtain ⟨x₁,y₁,z₁⟩ := step_mono hr hx hy p 0 i (Nat.zero_le _)
  obtain ⟨x₂,y₂,z₂⟩ := step_mono hr hx hy p i _ hi
  obtain ⟨-,hx',-,hy',-,hz'⟩ := maximum (x := x) (y := y) hp
  exact ⟨hp.1.trans x₁,x₂.trans hx',hp.2.2.1.trans y₁,y₂.trans hy',
    hp.2.2.2.2.1.trans z₁,z₂.trans hz'⟩

theorem maximal (hr : 0 < r) (hx : allowed r x)
    (hp : 0 < p.x) (fits : Fits a r x y p k) : k ≤ pairs a r x y p := by
  have hm := fits.2.1
  rw [even_track] at hm
  dsimp at hm
  have hx' : 1 ≤ x := by linarith [hx.1]
  have hn : k ≤ a.toNat := by
    have h : (k : ℤ) ≤ k*x := by nlinarith
    omega
  classical
  unfold pairs
  exact Nat.le_findGreatest hn fits

theorem steps_upper (hx : allowed r x) (hp : InBox a r p) (y : ℤ) :
    r * (2*(pairs a r x y p : ℤ)) ≤ 4*a := by
  have hm := (maximum (x := x) (y := y) hp).2.1
  rw [even_track] at hm
  dsimp at hm
  have h := mul_le_mul_of_nonneg_left hx.1 (Int.natCast_nonneg (pairs a r x y p))
  linarith [hp.1]

theorem survives (hr : 0 < r) (ha : 8*r ≤ a) (hx : allowed r x) (hy : allowed r y)
    (hp : InBox a r p) (hz : 8*p.z ≤ r^2) (px : 4*p.x ≤ a) (pyy : 4*p.y ≤ a) :
    a ≤ 4*r * (2*(pairs a r x y p : ℤ)) := by
  let k := (a / (4*r)).toNat
  have hp' : 0 < 4*r := by omega
  have hk : (k : ℤ) = a / (4*r) :=
    Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) hp'.le)
  have h₁ : (k : ℤ)*(4*r) ≤ a := by rw [hk]; exact Int.ediv_mul_le _ hp'.ne'
  have h₂ : a < ((k : ℤ)+1)*(4*r) := by
    rw [hk]
    exact (Int.ediv_lt_iff_lt_mul hp').mp (by omega)
  have h₃ : (0 : ℤ) ≤ k := Int.natCast_nonneg _
  have xp : 0 < x := by linarith [hx.1]
  have yp : 0 < y := by linarith [hy.1]
  have hfit : Fits a r x y p k := by
    unfold Fits InBox
    rw [even_track]
    dsimp
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · linarith [hp.1,mul_nonneg h₃ xp.le]
    · linarith [mul_le_mul_of_nonneg_left hx.2 h₃]
    · linarith [hp.2.2.1,mul_nonneg h₃ yp.le]
    · linarith [mul_le_mul_of_nonneg_left hy.2 h₃]
    · linarith [hp.2.2.2.2.1,mul_nonneg h₃ (add_nonneg (sq_nonneg x) (sq_nonneg y))]
    · have h₄ := mul_le_mul_of_nonneg_left (add_le_add
        (pow_le_pow_left₀ xp.le hx.2 2) (pow_le_pow_left₀ yp.le hy.2 2)) h₃
      linarith [mul_le_mul_of_nonneg_right h₁ hr.le, mul_le_mul_of_nonneg_right ha hr.le,
        sq_nonneg r]
  have hmax : (k : ℤ) ≤ (pairs a r x y p : ℤ) := by
    have := maximal hr hx hp.1 hfit
    omega
  linarith [mul_le_mul_of_nonneg_right hmax hr.le]

end OptimalInner.Outer
