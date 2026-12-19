import OnlineReachabilityPreservers.RankWindowTransfer

/-! Compare the bound with the required fraction of the main row. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.RankWindows
variable {B S K q c r m D L : ℕ}

theorem insufficient (pb : 0 < B) (ps : 0 < S) (pk : 0 < K)
    (scale : K = 16*(c+1)*(r+1)) (enough : c*(1+B*K) ≤ S)
    (pref : K*m = B*D) (width : D = K*K*S) (size : L = K*S)
    (fit : q ≤ c*(1+B*D/L)) :
    r*((L+q)*B + (S*B + (q*B + (S*B + S*q))) + m) < B*D := by
  have pl : 0 < L := by rw [size];positivity
  have e : B*D = (B*K)*L := by rw [size,width];ring
  rw [e,Nat.mul_div_cancel _ pl] at fit
  have cap : q ≤ S := fit.trans enough
  have b : 1 ≤ B*K := Nat.mul_pos pb pk
  have q' : q ≤ 2*c*(B*K) := by
    apply fit.trans
    calc
      _ ≤ c*(B*K+B*K) := Nat.mul_le_mul_left c (Nat.add_le_add_right b _)
      _ = _ := by ring
  have cost : m = B*K*S := Nat.eq_of_mul_eq_mul_left pk (by rw [pref,width]; ring)
  have small : r*((2*c+2)*K+4) < K*K := by
    rw [scale]
    nlinarith [Nat.zero_le (c*r*r),Nat.zero_le (c*c*r),Nat.zero_le (c*c*r*r),
      Nat.zero_le (c*r),Nat.zero_le (c*c),Nat.zero_le (r*r)]
  rw [size,cost,width]
  calc
    _ ≤ r*((K*S+S)*B + (S*B + (S*B + (S*B + S*(2*c*(B*K))))) + B*K*S) := by
      gcongr
    _ = r*((2*c+2)*K+4)*(B*S) := by ring
    _ < K*K*(B*S) := Nat.mul_lt_mul_of_pos_right small (Nat.mul_pos pb ps)
    _ = _ := by ring

namespace Plan

theorem fails {g : Plan} (pb : 0 < B) (ps : 0 < S) (pk : 0 < K)
    (scale : K = 16*(c+1)*(r+1)) (enough : c*(1+B*K) ≤ S)
    (pref : K*g.m = B*D) (width : D = K*K*S) (size : L = K*S)
    (row : g.N = B*D)
    (room : ∀ x, g.m ≤ x → x < g.N → 4^(x%(K*K)+1) ≤ x/D)
    (cost : ∀ j, g.a j = ((g.m+j.val)/D - 4^((g.m+j.val)%(K*K)+1))*D) :
    ¬ HalfSixRowPacking g.rows g.main L c r := by
  have len : (g.rows g.main).length = B*D := by simp [spine,row]
  intro pack
  obtain ⟨q,fit,lists,sub,apart,short,keep,arc,early⟩ := pack
  rw [len] at fit keep
  let p : Parts g q L := ⟨lists,sub,apart,short⟩
  have pd : 0 < D := by rw [width]; positivity
  have high := packing_bound (p.pack pd row room cost arc early) width ps
  have all := p.total.trans (Nat.add_le_add_right high g.m)
  exact (insufficient pb ps pk scale enough pref width size fit).not_ge
    (keep.trans (Nat.mul_le_mul_left r all))

end Plan
end OnlineReachabilityPreservers.RankWindows
