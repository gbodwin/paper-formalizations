import Geometry.Grid
import Mathlib.Data.Int.Interval
open SimpleGraph Finset Final
open scoped Classical
namespace Geometry
noncomputable section
variable {D : Type} {q r k F J Y : ℕ}

structure Chart (D : Type) (q r k F J Y : ℕ) where
  qp : 0 < q
  fp : 0 < F
  jp : 0 < J
  yp : Y ≤ F*q
  a : D → ℤ
  b : D → ℤ
  x : Key r k × Key r k → ℤ
  y : Key r k × Key r k → ℤ
  ab : ∀ d, 0 ≤ a d ∧ a d < q ∧ 0 ≤ b d ∧ b d < q ∧ (F : ℤ)*b d < Y
  xy : ∀ t, 0 ≤ x t ∧ x t < (F : ℤ)*q ∧ 0 ≤ y t ∧ y t < Y
  di : ∀ d d', a d = a d' → b d = b d' → d = d'
  ti : ∀ t u, x t = x u → y t = y u → t = u
  coarse : ∀ t u, t.1.1 = u.1.1 → t.2.1 = u.2.1 →
    |x t - x u| ≤ (J : ℤ)*q ∧ |y t - y u| ≤ (J : ℤ)*q

namespace Chart
variable (g : Chart D q r k F J Y)

abbrev Axis (n : ℕ) := ↥(Ico (0 : ℤ) (n : ℤ))
abbrev Box (F q Y : ℕ) := Axis (2*(F*q)) × Axis (2*Y) × Axis (12*(F*q^2))
abbrev Path (D : Type) (q r k : ℕ) := Track D (q^2) r k

lemma axis (n : ℕ) : Fintype.card (Axis n) = n := by simp [Axis]
lemma box : Fintype.card (Box F q Y) = 48*(F*q)*Y*(F*q^2) := by
  simp only [Box,Fintype.card_prod,axis]
  ring

def z (d : D) : ℤ := 4*(q : ℤ)^2 - g.a d ^ 2 - g.b d ^ 2
def rate (d : D) : ℤ := 4*(q : ℤ)^2 + g.a d ^ 2 + g.b d ^ 2

lemma bounds (d : D) : 2*(q : ℤ)^2 ≤ g.z d ∧ g.z d ≤ 4*(q : ℤ)^2 ∧
    3*(q : ℤ)^2 ≤ g.rate d-1 ∧ 1 < g.rate d := by
  obtain ⟨a,b,c,e,_⟩ := g.ab d
  have po : (1 : ℤ) ≤ q := by have := g.qp; omega
  unfold z rate
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith [sq_nonneg (g.a d),sq_nonneg (g.b d)]

def offset (p : Path D q r k) : ℤ :=
  p.1.2.val - 2*g.a p.1.1*g.x p.2 - 2*g.b p.1.1*g.y p.2

def point (p : Path D q r k) (j : ℕ) : Box F q Y := by
  let i : ℤ := ↑(min j F : ℕ)
  refine (⟨g.x p.2+i*g.a p.1.1,mem_Ico.mpr ?_⟩,⟨g.y p.2+i*g.b p.1.1,mem_Ico.mpr ?_⟩,
    ⟨4*((F : ℤ)*q^2)+g.offset p+i*g.z p.1.1,mem_Ico.mpr ?_⟩)
  all_goals
    obtain ⟨ax,bx,ay,by',ey⟩ := g.ab p.1.1
    obtain ⟨x,x',y,y'⟩ := g.xy p.2
    have ypos : (Y : ℤ) ≤ (F : ℤ)*q := by exact_mod_cast g.yp
    have hi : i ≤ F := by simp [i]
    have lo : 0 ≤ i := by simp [i]
    have ax' : i*g.a p.1.1 ≤ (F : ℤ)*q := mul_le_mul hi bx.le ax (by omega)
    have ay' := mul_le_mul_of_nonneg_right hi ay
  · push_cast
    exact ⟨add_nonneg x (mul_nonneg lo ax),by omega⟩
  · push_cast
    exact ⟨add_nonneg y (mul_nonneg lo ay),by omega⟩
  · push_cast
    have xa := mul_le_mul bx.le x'.le x (by omega)
    have ya := mul_le_mul by'.le (y'.le.trans ypos) y (by omega)
    have z := g.bounds p.1.1
    have zu := mul_le_mul hi z.2.1 (by nlinarith [z.1]) (by omega)
    have zl := mul_nonneg lo (by nlinarith [z.1] : 0 ≤ g.z p.1.1)
    have cl : (p.1.2.val : ℤ) < (q : ℤ)^2 := by exact_mod_cast p.1.2.isLt
    have fl : (q : ℤ)^2 ≤ (F : ℤ)*q^2 := le_mul_of_one_le_left (by positivity)
      (by have := g.fp; omega)
    unfold offset
    constructor <;> nlinarith [mul_nonneg ax x,mul_nonneg ay y]

def potential (d : D) (v : Box F q Y) : ℤ :=
  2*g.a d*v.1.val + 2*g.b d*v.2.1.val + v.2.2.val - 4*((F : ℤ)*q^2)

lemma eval_pt (d : D) (p : Path D q r k) (j : ℕ) (hj : j ≤ F) :
    g.potential d (g.point p j) =
      2*g.a d*(g.x p.2+j*g.a p.1.1) + 2*g.b d*(g.y p.2+j*g.b p.1.1)
        + g.offset p+j*g.z p.1.1 := by
  simp only [potential,point,min_eq_left hj]
  ring
end Chart
end
end Geometry
