import StretchGap
import FiniteMoment
set_option autoImplicit false
namespace Bridge.Clean.Stretch
variable {n p k T C B j L r : Nat}

/-- This one-size premise only asks about a prefix of the demand budgets. -/
def Local (n p C : Nat) :=
  ∀ r, 0<r → r≤p → r≤n →
    ∃ m R, Offline.Value n r R ∧ Universal n r 2 1 m ∧ m≤C*R

def cutoff (C : Nat) := (1980*C)^3+1

theorem selectBudget (jn : 0<j) (size : 4*j≤n) (large : L*L≤n)
    (high : j*n < p*p) : ∃ r, 0<r ∧ L≤r ∧ r≤n ∧ r≤p ∧ j*n < r*r ∧ r*r ≤ 4*j*n := by
  let u := (j*n).sqrt
  have s : u*u ≤ j*n := Nat.sqrt_le _
  have t : j*n < (u+1)*(u+1) := Nat.lt_succ_sqrt _
  have a := Nat.le_mul_of_pos_left n jn
  have pos : 0<u := by
    by_cases h : u=0
    · rw [h] at t; omega
    omega
  have b : (u+1)*(u+1) ≤ 4*j*n := by
    calc
      _ ≤ (2*u)*(2*u) := Nat.mul_self_le_mul_self_iff.mpr (by omega)
      _ = 4*(u*u) := by rw [show 4=2*2 by rfl];ac_rfl
      _ ≤ _ := by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ s
  exact ⟨u+1,by omega,Nat.mul_self_le_mul_self_iff.mp (by omega),
    Nat.mul_self_le_mul_self_iff.mp (Nat.le_trans b (Nat.mul_le_mul_right n size)),
    Nat.mul_self_lt_mul_self_iff.mp (Nat.lt_of_le_of_lt s high),t,b⟩

theorem narrow (graph : Fan.TriangleRemoval) (C : Nat) :
    ∃ N, ∀ n p, N≤n → Local n p C → p*p ≤ cutoff C*n := by
  let j := cutoff C
  have jp : 0<j := Nat.succ_pos _
  obtain ⟨L,z⟩ := Fan.savings graph (4*j) (by omega)
  refine ⟨L*L+4*j,?_⟩
  intro n p hn loc
  apply Nat.le_of_not_gt
  intro high
  obtain ⟨r,rp,lr,rn,pr,wide,small⟩ := selectBudget (j:=j) (L:=L) jp
    (by omega : 4*j≤n) (by omega) high
  have price : Fan.removal r ≤ n :=
    Nat.le_of_mul_le_mul_left (Nat.le_trans (z r lr) small) (by omega)
  obtain ⟨m,R,v,cap,lo⟩ := loc r rp pr rn
  have width : (1980*C)^3*n < r*r :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right n (Nat.le_succ _)) wide
  have fit : r ≤ n*n := Nat.le_trans rn (Nat.le_mul_of_pos_left n (by omega))
  exact Nat.not_le_of_gt (ratio (by omega) rp fit (by decide) cap v price width) lo

/-- The ordered comparison uses the original finite definition and the
approved infinite one. The same comparison holds for the old infinite
maximum, by inclusion. No global ADP premise appears here. -/
theorem orderedLocal (graph : Fan.TriangleRemoval) (C : Nat) :
    ∃ N, ∀ n p k T B, N≤n → 0<n → 0<p → 5≤k → n < 2^(k+1) → Local n p C →
      Maximum true n p k T → Strong.Opt n p B →
      B≤T ∧ T≤(4099+4*cutoff C)*B := by
  obtain ⟨N,v⟩ := narrow graph C
  refine ⟨N,?_⟩
  intro n p k T B big hn hp hk log loc sys opt
  have j : 0<cutoff C := Nat.succ_pos _
  have cap := v n p big loc
  have cov : n*(p*p)≤(cutoff C*n)*(cutoff C*n) := by
    have hi := Nat.le_trans cap (Nat.mul_le_mul_right n
      (Nat.le_mul_of_pos_right (cutoff C) j))
    apply Nat.le_trans (Nat.mul_le_mul_left _ hi)
    exact Nat.le_of_eq (by ac_rfl)
  refine ⟨sys.2 _ (Strong.oldBound opt.1 k),?_⟩
  have ub := Hop.Gap.Short.logarithmic sys.1 hk log cov
  apply Nat.le_trans _ (Nat.mul_le_mul_left (4099+4*cutoff C) (Strong.baseline hn hp opt).1)
  rw [Nat.add_mul,Nat.mul_assoc]
  exact ub

end Bridge.Clean.Stretch
