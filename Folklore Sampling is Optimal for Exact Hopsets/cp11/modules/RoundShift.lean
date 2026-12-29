import Thin
namespace BH.Source

theorem dense_grid (n p T : ℕ) (hn : 3 ≤ n) (hp : 1 ≤ p) (ht : 1 ≤ T)
    (log : Real.log n ≤ T) (tp : T ≤ p) (dense : n ≤ 8192*p)
    (fit : 4194304*p*T ≤ n^2) : ShiftSupply n p T := by
  obtain ⟨a,ha,low,high⟩ := ceiling_pow (p*T) 1 2 (by decide) le_rfl (Nat.mul_pos hp ht)
  rw [mul_one] at low high
  let M := 512*a
  have pos : 0 < M := Nat.mul_pos (by decide) ha
  have fits : 2*M ≤ n := by
    by_contra! h
    have l := Nat.pow_lt_pow_left h (by decide : (2:ℕ)≠0)
    unfold M at l
    linarith only [high,l,fit]
  let L := n/M
  have hl : 2 ≤ L := (Nat.le_div_iff_mul_le pos).mpr fits
  have len : L*M ≤ n := Nat.div_mul_le_self _ _
  have ub : n < 2*L*M := by
    apply (Nat.div_lt_iff_lt_mul pos).mp
    change L < 2*L
    omega
  have la : L ≤ 16*a := by
    apply Nat.le_of_mul_le_mul_right _ pos
    apply len.trans
    unfold M
    linarith only [dense,low,Nat.le_mul_of_pos_right p ht]
  let C := (128*a)/L
  have cap : 4*L*C ≤ M := by
    have u : C*L ≤ 128*a := Nat.div_mul_le_self _ _
    unfold M
    linarith only [u]
  have cc : 128*a < (C+1)*L := (Nat.div_lt_iff_lt_mul (show 0<L by omega)).mp
    (show C<C+1 by omega)
  let q := max 1 (L/(16*T))
  have hq : 1 ≤ q := le_max_left _ _
  have qu : L < (q+1)*(16*T) :=
    (Nat.div_lt_iff_lt_mul (by positivity : 0 < 16*T)).mp
      (Nat.lt_succ_of_le (le_max_right _ _))
  have scale : q=1 ∨ 16*q*Real.log n ≤ (L:ℝ) := by
    unfold q
    rcases le_total (L/(16*T)) 1 with h|h
    · exact Or.inl (max_eq_left h)
    right
    rw [max_eq_right h]
    apply (log_scale log).trans
    apply Nat.cast_le.mpr
    rw [mul_comm 16,mul_assoc]
    exact Nat.div_mul_le_self _ _
  let b := p/(256*a)+1
  have bmin : p < b*(256*a) :=
    (Nat.div_lt_iff_lt_mul (by positivity : 0 < 256*a)).mp
      (Nat.lt_succ_self _)
  have bmax : b*(256*a) ≤ p+256*a := by
    unfold b
    rw [add_mul,one_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) le_rfl
  have ranks : b ≤ C*q+1-q := by
    have u : 64*a+L ≤ C*L := by linarith only [cc,la]
    have v : L ≤ 32*q*T := by linarith only [qu,Nat.le_mul_of_pos_left T hq]
    have rank : 2*a + q*T ≤ C*q*T := by
      have ge : 1 ≤ C := Nat.div_pos (by omega) (by omega)
      have h := Nat.le_mul_of_pos_left (32*q*T-L) ge
      have e := Nat.mul_sub C (32*q*T) L
      have g := Nat.sub_add_cancel (Nat.mul_le_mul_left C v)
      linarith only [u,h,e,g,Nat.sub_add_cancel v]
    have hh : p < (C*q+1-q)*(256*a) := by
      suffices u' : p*T < (C*q+1-q)*(256*a)*T from Nat.lt_of_mul_lt_mul_right u'
      have h0 : q ≤ C*q+1 := by
        have hle : 1 ≤ C := Nat.div_pos (by omega) (by omega)
        exact (Nat.le_mul_of_pos_left _ hle).trans (Nat.le_succ _)
      have e := congrArg (fun z => z*T*a) (Nat.sub_add_cancel h0)
      linarith only [e,Nat.mul_le_mul_right a rank,low,Nat.zero_le (p*T),Nat.zero_le (T*a)]
    exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < 256*a)).mpr hh
  have small : a ≤ 2*p := by
    by_contra! h
    linarith only [high,Nat.mul_le_mul_left p tp,Nat.pow_lt_pow_left h (by decide : (2:ℕ)≠0)]
  have hM : M/2 = 256*a := by unfold M;omega
  have cnt : b*(M/2) ≤ n^2 := by rw [hM];linarith only [bmax,small,fit,Nat.le_mul_of_pos_right p ht]
  have grid := thin L M C q b n p hn hp hq hl cap (by rw [hM];exact bmin.le) ranks scale len cnt
  refine ⟨L,b,hl,?_,?_,?_,grid⟩
  · have r := Nat.pow_le_pow_left len 2
    unfold M at r
    linarith only [r,Nat.mul_le_mul_right (L^2) low.le,Nat.zero_le (p*T*L^2)]
  · unfold M at ub
    linarith only [Nat.pow_le_pow_left ub.le 2,Nat.mul_le_mul_right (L^2) high]
  unfold M at ub
  linarith only [Nat.mul_le_mul_left b ub.le,Nat.mul_le_mul_right L bmax,
    Nat.mul_le_mul_right L small,Nat.zero_le (L*p)]

theorem rounded4 (n p T : ℕ) (hn : 3 ≤ n) (hp : 1 ≤ p) (ht : 1 ≤ T)
    (log : Real.log n ≤ T) (enough : T^3 ≤ p) (fit : 4194304*p*T ≤ n^2) :
    ShiftSupply n p T := by
  rcases le_total n (8192*p) with d|d
  · have h := Nat.pow_le_pow_right ht (by decide : 1 ≤ 3)
    rw [pow_one] at h
    exact dense_grid n p T hn hp ht log (h.trans enough) d fit
  exact appendix_grid n p T hn hp ht log enough d
end BH.Source
