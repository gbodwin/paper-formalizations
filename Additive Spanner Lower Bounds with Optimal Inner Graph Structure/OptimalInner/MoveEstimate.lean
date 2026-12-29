import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pages 22–28. Multiply each move difference by D = x² + y².
The scalar projection's norm cancels in this expression. The reference
unit length needs balanced counts of the two kinds of moves. -/
namespace OptimalInner.Move
noncomputable section

def D (x y : ℝ) := x^2+y^2
def gain (x w : ℝ) := 2*x*w-w^2
def excess (x y ψ L len score : ℝ) := D x y*len - 2*(ψ+L)*score

structure Params (r c x y ψ L : ℝ) : Prop where
  rp : 0 < r
  cp : 4 ≤ c
  xp : r/2 ≤ x
  xu : x ≤ r
  yp : r/2 ≤ y
  yu : y ≤ r
  close : 16*c^3*(x-y) ≤ r
  close' : 16*c^3*(y-x) ≤ r
  pipe : 0 < ψ
  inner : 0 ≤ L
  small : 8*c^3*L ≤ ψ

variable {r c x y ψ L w len : ℝ}

theorem swap (p : Params r c x y ψ L) : Params r c y x ψ L :=
  ⟨p.rp,p.cp,p.yp,p.yu,p.xp,p.xu,p.close',p.close,p.pipe,p.inner,p.small⟩

theorem den (p : Params r c x y ψ L) :
    0 < D x y ∧ r^2 ≤ 2*D x y ∧ D x y ≤ 2*r^2 := by
  have h₁ : 0 < x := by linarith [p.rp,p.xp]
  have h₂ : 0 < y := by linarith [p.rp,p.yp]
  unfold D
  refine ⟨by linarith [sq_pos_of_pos h₁,sq_nonneg y],?_,?_⟩
  · linarith [pow_le_pow_left₀ (half_pos p.rp).le p.xp 2,
      pow_le_pow_left₀ (half_pos p.rp).le p.yp 2]
  · linarith [pow_le_pow_left₀ h₁.le p.xu 2,pow_le_pow_left₀ h₂.le p.yu 2]

theorem imbalance (p : Params r c x y ψ L) :
    4*c^3*(2*x^2-D x y) ≤ D x y := by
  have h := mul_le_mul_of_nonneg_right p.close (show 0 ≤ x+y by linarith [p.xp,p.yp,p.rp])
  have h' := mul_le_mul_of_nonneg_left (add_le_add p.xu p.yu) p.rp.le
  have h'' := (den p).2.1
  unfold D at *
  linarith only [h,h',h'']

theorem far_score (p : Params r c x y ψ L)
    (far : 7*r ≤ 16*c*(w-x) ∨ 7*r ≤ 16*c*(x-w)) :
    8*c^2*(D x y-2*gain x w) ≥ D x y := by
  have h : 49*r^2 ≤ 256*c^2*(w-x)^2 := by
    rcases far with h | h <;>
      linarith only [pow_le_pow_left₀ (show 0 ≤ 7*r by linarith [p.rp]) h 2]
  have hb := imbalance p
  have hc : 0 < c := by linarith [p.cp]
  have hD := den p
  have hi : 16*c^2*(2*x^2-D x y) ≤ D x y := by
    apply le_of_mul_le_mul_left _ hc
    linarith only [hb,mul_le_mul_of_nonneg_right p.cp hD.1.le]
  unfold gain
  linarith only [hi,h,hD.2.2,hD.1]

theorem backward (p : Params r c x y ψ L) (hw : r/2 ≤ w) (hu : w ≤ r)
    (hl : ψ ≤ len) : D x y*ψ ≤ excess x y ψ L len (-gain x w) := by
  have hg : 0 ≤ gain x w := by
    unfold gain
    linarith [mul_nonneg (show 0 ≤ w by linarith [p.rp]) (show 0 ≤ 2*x-w by linarith [p.xp])]
  unfold excess
  linarith only [mul_le_mul_of_nonneg_left hl (den p).1.le,
    mul_nonneg (add_nonneg p.pipe.le p.inner) hg]

theorem near (p : Params r c x y ψ L) (hl : ψ ≤ len) (w : ℝ) :
    -(D x y*ψ) ≤ c^3*excess x y ψ L len (gain x w) := by
  have h₁ := mul_le_mul_of_nonneg_right (imbalance p) p.pipe.le
  have h₂ := mul_le_mul_of_nonneg_left p.small (den p).1.le
  have hp : 0 ≤ c^3 := pow_nonneg (by linarith [p.cp]) _
  have h₃ := mul_le_mul_of_nonneg_left (show gain x w ≤ x^2 by
    unfold gain; nlinarith [sq_nonneg (w-x)]) (mul_nonneg hp (add_nonneg p.pipe.le p.inner))
  have h₄ := mul_le_mul_of_nonneg_left hl (mul_nonneg hp (den p).1.le)
  have h₅ := mul_nonneg (mul_nonneg hp p.inner) (sq_nonneg y)
  have h₆ := mul_nonneg (den p).1.le p.pipe.le
  unfold excess D at *
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

theorem far_sink (p : Params r c x y ψ L)
    (far : 7*r ≤ 16*c*(w-x) ∨ 7*r ≤ 16*c*(x-w)) (hl : ψ ≤ len) :
    D x y*ψ ≤ 16*c^2*excess x y ψ L len (gain x w) := by
  have hs := far_score p far
  have h₁ := mul_le_mul_of_nonneg_right hs (add_nonneg p.pipe.le p.inner)
  have h₂ := mul_le_mul_of_nonneg_right p.cp (mul_nonneg (sq_nonneg c) p.inner)
  have h₃ : 32*c^2*L ≤ ψ := by linarith [p.small]
  have h₄ := mul_le_mul_of_nonneg_left h₃ (den p).1.le
  have h₅ := mul_le_mul_of_nonneg_left hl (mul_nonneg (sq_nonneg c) (den p).1.le)
  have h₆ := mul_nonneg (den p).1.le p.inner
  unfold excess
  linarith only [h₁,h₄,h₅,h₆,mul_nonneg (den p).1.le p.pipe.le]

theorem zigzag (p : Params r c x y ψ L) (w s : ℝ) (hs : s ≤ 0) (hl : 2*ψ ≤ len) :
    D x y*ψ ≤ 2*excess x y ψ L len (s+gain x w) := by
  have h₁ := near p le_rfl w
  have h₂ : 2 ≤ c^3 := by nlinarith [p.cp, pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) p.cp 3]
  have h₃ : -(D x y*ψ) ≤ 2*excess x y ψ L ψ (gain x w) := by
    by_cases h : 0 ≤ excess x y ψ L ψ (gain x w)
    · linarith [mul_nonneg (den p).1.le p.pipe.le]
    · linarith only [h₁,mul_le_mul_of_nonpos_right h₂ (le_of_not_ge h)]
  have h₄ := mul_le_mul_of_nonneg_left hl (den p).1.le
  have h₅ := mul_nonpos_of_nonneg_of_nonpos (add_nonneg p.pipe.le p.inner) hs
  unfold excess at *
  linarith only [h₃,h₄,h₅]

theorem same (p : Params r c x y ψ L) (hl : ψ+L ≤ len) (w : ℝ) :
    D x y*(ψ+L)-2*(ψ+L)*x^2 ≤ excess x y ψ L len (gain x w) := by
  unfold excess gain
  linarith only [mul_le_mul_of_nonneg_left hl (den p).1.le,
    mul_nonneg (add_nonneg p.pipe.le p.inner) (sq_nonneg (x-w))]

theorem same_pair (p : Params r c x y ψ L) {len' : ℝ}
    (hl : ψ+L ≤ len) (hl' : ψ+L ≤ len') (w v : ℝ) :
    0 ≤ excess x y ψ L len (gain x w) + excess x y ψ L len' (gain y v) := by
  have h := same p hl w
  have h' := same (swap p) hl' v
  unfold excess D at *
  linarith only [h,h']

end
end OptimalInner.Move
