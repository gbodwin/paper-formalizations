prelude
import Forced49
namespace Blocks49
open JointCover LocalGraph Gap48
variable {r x N : Nat}

theorem parameters (s : Scale r x N) :
    let W := x^10
    let m := W/(8*r)
    4≤m ∧ m+m≤N ∧ m*r<W ∧ 8*W≤N.log2*m ∧ m*N.log2≤12*W ∧ x^30<N-1 := by
  intro W m
  have p := s.large
  have big := s.big
  have hr := s.logs.2
  have h : 32*r≤W := by
    unfold W
    rw [Nat.pow_succ x 9]
    exact Nat.mul_le_mul (Nat.le_trans (Nat.le_trans (by decide) big) (Nat.le_self_pow (by decide) _)) hr
  have z : 4 ≤ m := (Nat.le_div_iff_mul_le (by omega : 0<8*r)).mpr (by omega)
  have low := Nat.mul_div_le W (8*r)
  have high := Nat.mod_add_div W (8*r)
  have mod := Nat.mod_lt W (by omega : 0<8*r)
  change 8*r*m ≤ W at low
  change W%(8*r)+8*r*m=W at high
  have v := Nat.mul_le_mul_left r z
  have j : 4*x^30 ≤ N := by
    rw [s.size,Nat.pow_add x 50 30]
    exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_trans (by decide) big)
      (Nat.le_self_pow (by decide) _))
  have pw : x^10 ≤ x^30 := Nat.pow_le_pow_right s.pos (by decide)
  have q := Nat.div_le_self W (8*r)
  have d : 0<x^30 := Nat.pow_pos s.pos
  change m≤W at q
  change W≤x^30 at pw
  rw [s.logs.1]
  rw [Nat.mul_assoc 8 r m] at low high
  rw [Nat.mul_comm m r,Nat.mul_comm m (80*r),Nat.mul_assoc 80 r m]
  omega

theorem example49 (r : Nat) (hr : 1024≤r) :
    let x := 2^r
    let N := x^80
    let W := x^10
    let m := W/(8*r)
    4≤m ∧ m+m≤N ∧ 8*W≤N.log2*m ∧ m*N.log2≤12*W ∧
    (∀ v, x^30 < load id (whole N) v) ∧ (cut N m).length*N.log2 ≤ 12*W*N ∧
    avoid (whole N) (cut N m) = left N m ∧
    Coordinate.Expands (left N m) W 12 (4^20) N.log2 ∧
    Pad.AllShort id (left N m) 12 W H (fee r N x) ∧
    ∀ a, a≤r → Impossible N m W a := by
  intro x N W m
  have s : Scale r x N := ⟨hr,rfl,rfl⟩
  obtain ⟨p,l,b,g,u,d⟩ := parameters s
  change 4≤m at p
  change m+m≤N at l
  have ex : Coordinate.Expands (left N m) W 12 (4^20) N.log2 :=
    expands l (by omega) (by decide) g
  have cost := Nat.mul_le_mul_right N.log2 (price (n:=N) (m:=m) (by omega))
  rw [Nat.mul_right_comm] at cost
  have rt := Coordinate.allShort mem (simple (keep (n:=N) m)) ex
    (Nat.pow_pos s.pos) (by decide) 1
  rw [size,Nat.one_mul,s.logs.1] at rt
  exact ⟨p,l,g,u,fun v => by rw [original];exact d,
    Nat.le_trans cost (Nat.mul_le_mul u (Nat.sub_le _ _)),exactCut,ex,rt,
    fun _ ha => obstruction (by omega) (by omega)
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ ha) b)⟩
end Blocks49
