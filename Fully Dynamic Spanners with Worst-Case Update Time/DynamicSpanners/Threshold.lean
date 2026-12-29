import DynamicSpanners.Results

namespace DynamicSpanners.Plan

def logWidth (n : ℕ) := n.log2+1
def root4 (n : ℕ) := 2^(n.log2/4+1)
def samples (a n : ℕ) := (a+7)*logWidth n
def height (n : ℕ) := logWidth (logWidth n)
def scale (a n : ℕ) := (samples a n).sqrt+1

theorem exp_sq {y : ℕ} (h : 4 ≤ y) : y^2 ≤ 2^y := by
  induction y, h using Nat.le_induction with
  | base => decide
  | succ y hy ih =>
    rw [Nat.pow_succ 2]
    apply le_trans _ (Nat.mul_le_mul_right 2 ih)
    have := Nat.mul_le_mul_left y hy
    rw [show (y+1)^2 = y*y + 2*y + 1 by ring,Nat.pow_two]
    omega

theorem width_le {n : ℕ} (h : 0 < n) : logWidth n ≤ n :=
  (Nat.log2_lt h.ne').mpr Nat.lt_two_pow_self

theorem arithmetic {a n T : ℕ} (large : 16*(a+7) ≤ n.log2) (len : T ≤ 4*n^2) :
    n ≤ root4 n ^ 4 ∧ root4 n ^ 4 ≤ 16*n ∧
    samples a n ≤ scale a n ^ 2 ∧ scale a n ^ 2 ≤ 4*samples a n ∧
    scale a n ≤ root4 n ∧ 2 ≤ scale a n ∧
    root4 n ≤ 2^(2^height n) ∧ 4^height n ≤ 4*(logWidth n)^2 ∧
    n^a*(T*((height n*root4 n+1)*n)) ≤ 2^(samples a n) := by
  have pos : 0 < n := by
    by_contra! hz
    have z : n = 0 := by omega
    subst n
    change 16*(a+7) ≤ 0 at large
    omega
  have qle : root4 n ≤ n :=
    (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show n.log2/4+1 ≤ n.log2 by omega)).trans (Nat.log2_self_le pos.ne')
  have nl : n ≤ 2^logWidth n := Nat.lt_log2_self.le
  have xp : 0 < samples a n := Nat.mul_pos (by omega) (Nat.succ_pos _)
  have hs := Nat.sqrt_pos.mpr xp
  have hq : scale a n ≤ root4 n := by
    let y := n.log2/2
    have ym : 4*(a+7) ≤ y := by unfold y; omega
    have ly : logWidth n ≤ 3*y := by unfold logWidth y; omega
    have bound : samples a n ≤ y^2 := by
      apply (Nat.mul_le_mul_left (a+7) ly).trans
      rw [← Nat.mul_assoc, Nat.pow_two]
      exact Nat.mul_le_mul_right y (by omega)
    have ex : y^2 < root4 n ^ 2 := by
      unfold root4
      rw [← Nat.pow_mul]
      exact (exp_sq (by omega : 4 ≤ y)).trans_lt
        (Nat.pow_lt_pow_right (by decide) (by unfold y; omega))
    have lt := bound.trans_lt ex
    by_contra! h
    unfold scale at h
    have m : root4 n ≤ (samples a n).sqrt := by omega
    rw [Nat.pow_two] at lt
    exact (Nat.not_lt_of_ge (Nat.le_sqrt.mp m)) lt
  refine ⟨?_,?_,(Nat.lt_succ_sqrt' _).le,?_,hq,Nat.succ_le_succ hs,?_,?_,?_⟩
  · unfold root4
    rw [← Nat.pow_mul]
    exact nl.trans (Nat.pow_le_pow_right (by decide) (by unfold logWidth; omega))
  · unfold root4
    rw [← Nat.pow_mul]
    apply le_trans _ (Nat.mul_le_mul_left 16 (Nat.log2_self_le pos.ne'))
    rw [show 16=2^4 by decide,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · unfold scale
    have b : (samples a n).sqrt+1 ≤ 2*(samples a n).sqrt := by omega
    exact (Nat.pow_le_pow_left b 2).trans (by
      rw [Nat.mul_pow,Nat.pow_two (samples a n).sqrt]
      exact Nat.mul_le_mul_left _ (Nat.sqrt_le _))
  · exact qle.trans (nl.trans (Nat.pow_le_pow_right (by decide) (Nat.lt_log2_self.le)))
  · have h : 2^height n ≤ 2*logWidth n := by
      unfold height logWidth
      rw [Nat.pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.log2_self_le (Nat.succ_ne_zero _))
    rw [show 4^height n = (2^height n)^2 by
      rw [← Nat.pow_mul,Nat.mul_comm,Nat.pow_mul]]
    exact (Nat.pow_le_pow_left h 2).trans (by rw [Nat.mul_pow])
  · have hp : height n ≤ n := (width_le (Nat.succ_pos n.log2)).trans (width_le pos)
    have m : height n * root4 n + 1 ≤ 2*n^2 := by
      have h := Nat.mul_le_mul hp qle
      have := Nat.mul_pos pos pos
      rw [Nat.pow_two]; omega
    have est := Nat.mul_le_mul_left (n^a) (Nat.mul_le_mul len (Nat.mul_le_mul_right n m))
    apply est.trans
    rw [show n^a * (4*n^2*(2*n^2*n)) = 8*n^(a+5) by rw [Nat.pow_add]; ring]
    have huge : 8 ≤ n^2 := (by decide : 8 ≤ 4^2).trans
      (Nat.pow_le_pow_left (by have := width_le pos; unfold logWidth at this; omega) _)
    apply (Nat.mul_le_mul_right _ huge).trans
    rw [← Nat.pow_add,show 2+(a+5) = a+7 by omega, samples,Nat.mul_comm (a+7),Nat.pow_mul]
    exact Nat.pow_le_pow_left nl _


theorem explicit42 {V : Type*} [LinearOrder V] [Fintype V] (a : ℕ) (gs : List (Graph V))
    (large : 16*(a+7) ≤ (Fintype.card V).log2) (len : gs.length ≤ 4*(Fintype.card V)^2) :
    let n := Fintype.card V
    let q := root4 n
    let h := scale a n
    let l := height n
    (three q (q^2*h) 2 l).Guarantee .three .three (samples a n) a (2*q^3*h) (2*4^l)
      ((3*l+4)*(q^2*h)*n) gs ∧
    ((3*l+4)*(q^2*h)*n)^2 ≤ 64*(3*l+4)^2*n^3*samples a n ∧
    (2*q^3*h)^4 ≤ (16^5 : ℕ)*n^3*(samples a n)^2 ∧
    2*4^l ≤ 8*(logWidth n)^2 := by
  obtain ⟨nq,qn,xh,hx,hq,hp,depth,factor,acc⟩ := arithmetic large len
  refine ⟨theorem42_finite gs nq xh hq hp depth acc,?_,?_,?_⟩
  · let n := Fintype.card V
    let q := root4 n
    let h := scale a n
    let l := height n
    calc
      _ = (3*l+4)^2*n^2*(q^4*h^2) := by dsimp [q,l,h,n]; ring
      _ ≤ (3*l+4)^2*n^2*((16*n)*(4*samples a n)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul qn hx)
      _ = _ := by dsimp [l,n]; ring
  · let n := Fintype.card V
    let q := root4 n
    let h := scale a n
    calc
      _ = 16*((q^4)^3*(h^2)^2) := by dsimp [q,h,n]; ring
      _ ≤ 16*((16*n)^3*(4*samples a n)^2) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left qn _) (Nat.pow_le_pow_left hx _))
      _ = _ := by dsimp [n]; ring
  · exact (Nat.mul_le_mul_left 2 factor).trans (by rw [← Nat.mul_assoc])
end DynamicSpanners.Plan
