import FromLattice
namespace BH.Source

def ChordSupply (n p T B : ℕ) :=
  ∃ H b : ℕ, 2 ≤ H ∧ p^3*T^4*H^4 ≤ n^4 ∧
    n^4 ≤ 16*B^8*256^3*p^3*T^4*H^4 ∧ GridFamily n p H b true

theorem rounded5 (n p T A r₀ : ℕ) (hn : 3 ≤ n) (hp : 1 ≤ p)
    (ht : 1 ≤ T) (ha : 1 ≤ A) (hr : 1 ≤ r₀) (vectors : Vectors A r₀)
    (log : Real.log n ≤ T) (large : r₀^8*T^4 ≤ p)
    (fits : 4096*A*(2048*A)^2*p*T ≤ n) :
    ChordSupply n p T (2048*A) := by
  have ht4 : 0 < T^4 := Nat.pow_pos ht
  have enough := (Nat.le_mul_of_pos_left (T^4) (Nat.pow_pos hr (n:=8))).trans large
  obtain ⟨r,rp,lo,hi⟩ := ceiling_pow p (T^4) 8 (by decide) ht4 enough
  have rr : r₀ ≤ r := by
    by_contra! lt
    exact (not_lt_of_ge ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left lt.le 8)).trans large)) lo
  obtain ⟨k,x,y,h,left,right⟩ := vectors r rr
  let q := k+2
  let B := 2048*A
  let R := B*r^3*T^2
  let L := 16*q*T
  have qp : 1 ≤ q := by unfold q;omega
  have bp : 2048 ≤ B := by unfold B;omega
  have rad : 2048 ≤ R := (bp.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos rp (n:=3)))).trans
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos ht (n:=2)))
  have length : q ≤ L := (Nat.le_mul_of_pos_left q (by decide : 0 < 16)).trans
    (Nat.le_mul_of_pos_right _ ht)
  have hl : 2 ≤ L := (show 2 ≤ q from Nat.le_add_left _ _).trans length
  have size : L*R^2 ≤ n := by
    apply le_trans _ fits
    change q ≤ A*r^2 at right
    change 16*q*T*(B*r^3*T^2)^2 ≤ 4096*A*B^2*p*T
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right T (Nat.mul_le_mul_left 16 right))).trans
    linarith only [Nat.mul_le_mul_left (16*A*B^2*T) hi]
  have mass : 16*p ≤ q*R^2 := by
    have base : 16*A ≤ B^2 := by
      have j := Nat.pow_le_pow_right (show 0 < B by omega) (by decide : 1 ≤ 2)
      rw [pow_one] at j
      exact (show 16*A ≤ B from Nat.mul_le_mul_right A (by decide)).trans j
    change r^2 ≤ A*q at left
    unfold R
    linarith only [Nat.mul_le_mul_left 16 lo.le,Nat.mul_le_mul_left (16*r^6*T^4) left,
      Nat.mul_le_mul_right (q*r^6*T^4) base]
  have count : p ≤ q*(2*R/3+1-(R+2)/3)^2 := by
    have upper : R ≤ 4*(2*R/3+1-(R+2)/3) := by omega
    have h1 := Nat.mul_le_mul_left q (Nat.pow_le_pow_left upper 2)
    linarith only [mass,h1]
  have safe : (L:ℝ)*(16*(r:ℝ)^3/(k+2:ℝ)) ≤ R/8 := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    unfold L q R
    push_cast
    have hb : (2048:ℝ) ≤ B := by exact_mod_cast bp
    have hT : (1:ℝ) ≤ T := by exact_mod_cast ht
    have hBT : (2048:ℝ) ≤ B*T := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right hBT
      (show (0:ℝ) ≤ (k+2:ℝ)*(r:ℝ)^3*T by positivity)]
  obtain ⟨K,len,ub⟩ := copies (L:=L) (M:=R^2) (by positivity) size
  have grid := chord_base L R k n p hn hp hl x y r h (by omega) safe (by positivity) count
    (log_scale log) K len length
  let H := (K+1)*L
  have bs : 1 ≤ B^8 := Nat.pow_pos (by omega)
  have low : p^3*T^4 ≤ (R^2)^4 := by
    unfold R
    have t := Nat.pow_le_pow_left lo.le 3
    linarith only [Nat.mul_le_mul_right (T^4) t, Nat.mul_le_mul_right (r^24*T^16) bs]
  have high : (R^2)^4 ≤ B^8*256^3*p^3*T^4 := by
    unfold R
    linarith only [Nat.mul_le_mul_right (B^8*T^4) (Nat.pow_le_pow_left hi 3)]
  refine ⟨H,k+2,hl.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos K)),?_,?_,grid⟩
  · change H*R^2 ≤ n at len
    linarith only [Nat.pow_le_pow_left len 4,Nat.mul_le_mul_right (H^4) low]
  change n^4 ≤ 16*B^8*256^3*p^3*T^4*H^4
  change n < 2*H*R^2 at ub
  linarith only [Nat.pow_le_pow_left ub.le 4,Nat.mul_le_mul_right (16*H^4) high]
end BH.Source
