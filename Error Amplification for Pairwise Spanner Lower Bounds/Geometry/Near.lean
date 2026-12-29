import Geometry.Support
open SimpleGraph Finset Final
open scoped Classical
namespace Geometry.Chart
noncomputable section
variable {D : Type} {q r k F J Y : ℕ}
variable (g : Chart D q r k F J Y)
lemma near (d : D) (b c : Branch D (q^2) r k) (same : hub b = hub c) :
    |g.potential d (g.point b.2 (stage F b.1)) - g.potential d (g.point c.2 (stage F c.1))| ≤
    ((4*J : ℕ) : ℤ)*(g.rate d-1) := by
  have s : b.1 = c.1 := congrArg (fun z => z.1.1) same
  have grp : b.2.1 = c.2.1 := congrArg (fun z => z.1.2.1) same
  have indices : b.2.2.1.1 = c.2.2.1.1 ∧ b.2.2.2.1 = c.2.2.2.1 := by
    have h := congrArg (fun z => z.1.2.2) same
    have h' := congrArg Prod.snd same
    cases he : c.1 <;> simp [hub,port,s,he] at h h'
    · exact ⟨congrArg Prod.fst h,h'⟩
    · exact ⟨h',congrArg Prod.fst h⟩
  obtain ⟨xb,yb⟩ := g.coarse b.2.2 c.2.2 indices.1 indices.2
  rw [s, g.eval_pt d _ _ (by unfold stage; split <;> omega),
      g.eval_pt d _ _ (by unfold stage; split <;> omega)]
  unfold offset
  rw [grp]
  have diff : ∀ d e, |g.a d-g.a e| ≤ (q : ℤ) ∧ |g.b d-g.b e| ≤ (q : ℤ) := by
    intro t u
    have := g.ab t
    have := g.ab u
    rw [abs_le,abs_le]; omega
  obtain ⟨xa,ya⟩ := diff d c.2.1.1
  have xx := mul_le_mul xa xb (abs_nonneg _) (by omega)
  have yy := mul_le_mul ya yb (abs_nonneg _) (by omega)
  rw [← abs_mul,abs_le] at xx yy
  have lo := mul_le_mul_of_nonneg_left (g.bounds d).2.2.1 (Nat.cast_nonneg (α := ℤ) J)
  push_cast
  rw [abs_le]
  constructor <;> linarith [mul_nonneg (Nat.cast_nonneg (α := ℤ) J) (sq_nonneg (q : ℤ))]

def make : Grid (Box F q Y) D (q^2) r k F (4*J) (12*F) :=
  ⟨g.fp,by have := g.jp; omega,by have := g.fp; omega,
    g.point,g.potential,g.rate,fun d => (g.bounds d).2.2.2,
    g.level,g.separate,g.step,g.wide,g.near⟩
end
end Geometry.Chart
