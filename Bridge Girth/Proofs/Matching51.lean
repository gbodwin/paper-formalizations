import SourceMoment
set_option autoImplicit false
namespace Bridge.Clean.FiniteScope
open Stretch Matching Wing.Option

-- The same external estimate used in T27 and C82.
def SparseMatching := ∀ c : Nat, ∃ L, ∀ p, L≤p → c*M p≤p*p

def Comparison (n p C N : Nat) :=
  ∀ r, 0<r → N≤r → r≤p → r≤n →
    ∃ m R, Offline.Value n r R ∧ Universal n r 2 1 m ∧ m≤C*R

theorem narrowMatching (ext : SparseMatching) (C N : Nat) :
    ∃ B, ∀ n p, B≤n → Comparison n p C N → p*p≤cutoff C*n := by
  let j := cutoff C
  have jp : 0<j := Nat.succ_pos _
  obtain ⟨L,z⟩ := ext (4*j*54)
  let W := N+L+2
  refine ⟨W*W+4*j,?_⟩
  intro n p hn loc
  apply Nat.le_of_not_gt
  intro high
  obtain ⟨r,rp,lr,rn,pr,wide,small⟩ := selectBudget (j:=j) (L:=W) jp
    (by omega : 4*j≤n) (by omega) high
  unfold W at lr
  have price : 54*M r≤n := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<4*j)
    rw [←Nat.mul_assoc]
    exact Nat.le_trans (z r (by omega)) small
  obtain ⟨m,R,v,cap,lo⟩ := loc r rp (by omega) pr rn
  have width : (1980*C)^3*n < r*r :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right n (Nat.le_succ _)) wide
  have fit : r ≤ n*n := Nat.le_trans rn (Nat.le_mul_of_pos_left n (by omega))
  have upper := cubic (by omega) rp fit (by decide) cap
  obtain ⟨u,opt⟩ := Offline.existsOpt (by omega : 0<n) rp
  have a := (Offline.theorem37 (by omega) rp fit v opt).2.1
  have t := Matching.theorem27 (by omega) (by omega) opt
  have low : R≤12*n := by omega
  have bad : n*n*(r*r) ≤ n*n*((1980*C)^3*n) := by
    calc
      _ ≤ (165*m)^3 := upper
      _ ≤ (165*(C*(12*n)))^3 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _
        (Nat.le_trans lo (Nat.mul_le_mul_left C low))) 3
      _ = _ := by
        rw [show 165*(C*(12*n))=(1980*C)*n by rw [show 1980=165*12 by rfl];ac_rfl,
          Nat.mul_pow,Nat.pow_succ n 2,Nat.pow_two]
        ac_rfl
  exact Nat.not_le_of_gt width (Nat.le_of_mul_le_mul_left bad (Nat.mul_pos (by omega) (by omega)))

theorem orderedMatching (ext : SparseMatching) (C N : Nat) :
    ∃ B, ∀ n p k a b, B≤n → 0<n → 0<p → 5≤k → n < 2^(k+1) → Comparison n p C N →
      Optimal true n p k a → Strong.Opt n p b →
      b≤a ∧ a≤(4099+4*cutoff C)*b := by
  obtain ⟨B,v⟩ := narrowMatching ext C N
  refine ⟨B,?_⟩
  intro n p k a b big hn hp hk log loc sys opt
  have j : 0<cutoff C := Nat.succ_pos _
  have cap := v n p big loc
  have cov : n*(p*p)≤(cutoff C*n)*(cutoff C*n) := by
    have hi := Nat.le_trans cap (Nat.mul_le_mul_right n
      (Nat.le_mul_of_pos_right (cutoff C) j))
    apply Nat.le_trans (Nat.mul_le_mul_left _ hi)
    exact Nat.le_of_eq (by ac_rfl)
  refine ⟨sys.2 _ (orderedAll opt.1 k),?_⟩
  have ub := Hop.Gap.Short.logarithmic (feasible sys.1) hk log cov
  apply Nat.le_trans _ (Nat.mul_le_mul_left (4099+4*cutoff C) (Strong.baseline hn hp opt).1)
  rw [Nat.add_mul,Nat.mul_assoc]
  exact ub
end Bridge.Clean.FiniteScope
