import OnlineReachabilityPreservers.RankWindowBudget

/-! Set the width from the actual mean of the whole family. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.RankWindows.Plan

private theorem landing {x D h : ℕ} (wide : 6 ≤ D) (ph : 0 < h) (lo : 4^h*D ≤ x) :
    4^(x%h+1) ≤ x/D ∧ (x/D - 4^(x%h+1))*D + 6 ≤ x := by
  have e : 4^(x%h+1) ≤ x/D :=
    (Nat.pow_le_pow_right (by decide : 0 < (4:ℕ)) (Nat.mod_lt x ph)).trans
      ((Nat.le_div_iff_mul_le (by omega : 0 < D)).mpr lo)
  have pos : 0 < 4^(x%h+1) := by positivity
  refine ⟨e,?_⟩
  calc
    _ ≤ (x/D - 4^(x%h+1))*D + D := Nat.add_le_add_left wide _
    _ = (x/D - 4^(x%h+1)+1)*D := by rw [add_mul,one_mul]
    _ ≤ x/D*D := Nat.mul_le_mul_right D (by omega)
    _ ≤ x := by rw [mul_comm];exact Nat.mul_div_le ..

private theorem assemble (c r K S B D m t L : ℕ)
    (scale : K = 16*(c+1)*(r+1)) (large : 16 ≤ K) (ps : 0 < S) (pb : 0 < B)
    (enough : c*(1+B*K) ≤ S) (width : D = K*K*S) (wide : 6 ≤ D)
    (lengthEq : L = K*S) (high : 16 ≤ L) (pm : 6 ≤ m) (mdef : m = 4^(K*K)*D)
    (pref : K*m = B*D) (cover : 2*m ≤ B*D) (len : m+t = B*D) :
    ∃ g : Plan, 2 ≤ g.N ∧ 2 ≤ g.w ∧
      ¬ HalfSixRowPacking g.rows g.main ((∑ i, (g.rows i).length)/g.p) c r := by
  let h := K*K
  have pk : 0 < K := by omega
  have ph : 0 < h := Nat.mul_pos pk pk
  have room : (m+t)+8*t+2 ≤ (4*t+2)*L := by
    have := Nat.mul_le_mul_left (4*t+2) high
    omega
  let w := (4*t+2)*L-((m+t)+8*t)
  let a := fun j : Fin t => ((m+j.val)/D - 4^((m+j.val)%h+1))*D
  have far (j : Fin t) : a j + 6 ≤ m+j.val :=
    (landing wide ph (show 4^h*D ≤ m+j.val by rw [← mdef];omega)).2
  let g : Plan := ⟨m,t,w,a,far⟩
  have total : (∑ i, (g.rows i).length) = (4*t+2)*L := by
    have eq := g.total
    change (∑ i, (g.rows i).length) + 4 = m+t+w+2*(4*t+2) at eq
    unfold w at eq
    omega
  have avg : (∑ i, (g.rows i).length)/g.p = L := by
    rw [total]
    exact Nat.mul_div_cancel_left L (by omega : 0 < 4*t+2)
  refine ⟨g,show 2 ≤ m+t by omega,show 2 ≤ w by unfold w;omega,?_⟩
  rw [avg]
  exact fails (g:=g) (D:=D) (L:=L) (c:=c) (r:=r) pb ps pk scale enough pref width lengthEq len
    (fun _ low _ => (landing wide ph (mdef ▸ low)).1) (fun _ => rfl)


theorem construction (c r : ℕ) :
    ∃ g : Plan, 2 ≤ g.N ∧ 2 ≤ g.w ∧
      ¬ HalfSixRowPacking g.rows g.main ((∑ i, (g.rows i).length)/g.p) c r := by
  let K := 16*(c+1)*(r+1)
  have large : 16 ≤ K := by unfold K; nlinarith
  have pk : 0 < K := by omega
  let h := K*K
  have ph : 0 < h := Nat.mul_pos pk pk
  let B := K*4^h
  have pb : 0 < B := by unfold B; positivity
  let S := c*(1+B*K)+1
  have ps : 0 < S := Nat.succ_pos _
  let D := h*S
  let L := K*S
  have high : 16 ≤ L := large.trans (Nat.le_mul_of_pos_right K ps)
  have wide : 6 ≤ D := by
    have : K ≤ D := (Nat.le_mul_of_pos_right K pk).trans (Nat.le_mul_of_pos_right h ps)
    omega
  let m := 4^h*D
  let t := B*D-m
  have pm : 6 ≤ m := wide.trans (Nat.le_mul_of_pos_left D (by positivity : 0 < 4^h))
  have pref : K*m = B*D := by unfold m B;exact (Nat.mul_assoc ..).symm
  have cover : 2*m ≤ B*D := by rw [← pref]; exact Nat.mul_le_mul_right m (by omega : 2 ≤ K)
  have len : m+t = B*D := Nat.add_sub_of_le ((Nat.le_mul_of_pos_left m pk).trans_eq pref)
  exact assemble c r K S B D m t L rfl large ps pb (Nat.le_succ _) rfl wide rfl high pm rfl pref cover len

end OnlineReachabilityPreservers.RankWindows.Plan
