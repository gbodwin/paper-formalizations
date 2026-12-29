prelude
import Inventory
namespace WalkMix
open LocalGraph JointCover
variable {n B d D q t : Nat} {f : State n}

def gap (x y : Nat) := (x-y)+(y-x)
def energy (f : State n) (u : V n → Nat) :=
  weighted f fun x => (gap (vol f * u x) (weighted f u))^2

/-- Squared, denominator-cleared contraction on degree-centered test functions. -/
def Contracts (f : State n) (B q : Nat) :=
  ∀ u, q^2 * energy f (act f B u) ≤ B^2 * energy f u

theorem init (s : Scale f B) (y : V n) :
    energy f (arrivals f B y 0) ≤ vol f ^ 3 := by
  have h : deg f y ≤ vol f := summand (mem y) _
  rw [energy,stationary s,Nat.pow_zero,Nat.one_mul,start]
  have h' (x : V n) : gap (vol f * hit y x) (deg f y) ≤ vol f := by
    unfold gap hit
    split <;> simp only [Nat.mul_one,Nat.mul_zero] <;> omega
  unfold weighted
  apply Nat.le_trans (mono (fun x _ => Nat.mul_le_mul_left (deg f x) (Nat.pow_le_pow_left (h' x) 2)))
  rw [mscale,Nat.pow_succ _ 2,Nat.mul_comm]; exact Nat.le_refl _

theorem iterate (s : Scale f B) (hc : Contracts f B q) (y : V n) (t : Nat) :
    (q^t)^2 * energy f (arrivals f B y t) ≤ (B^t)^2 * vol f ^ 3 := by
  induction t with
  | zero => simpa using init s y
  | succ t ih =>
    rw [forward,Nat.pow_succ q,Nat.pow_succ B,Nat.mul_pow,Nat.mul_pow,Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (hc _))
    apply Nat.le_trans _ (Nat.le_trans (Nat.mul_le_mul_left (B^2) ih) (Nat.le_of_eq (by ac_rfl)))
    exact Nat.le_of_eq (by ac_rfl)

theorem volume_small (f : State n) : vol f ≤ n*n := by
  have h (x : V n) : deg f x ≤ n :=
    Nat.le_trans (List.length_filter_le _ _) (by rw [row_len]; omega)
  have hs := mono (xs := vs n) (z := fun _ => n) (fun x _ => h x)
  rw [mconst,LocalGraph.size] at hs
  exact hs

theorem enough (f : State n) (ht : 2*n^4 ≤ q^t) :
    2^2 * vol f ^ 3 ≤ (q^t)^2 := by
  apply Nat.le_trans _ (Nat.pow_le_pow_left ht _)
  rw [Nat.mul_pow,← Nat.pow_mul]
  apply Nat.mul_le_mul_left
  apply Nat.le_trans (Nat.pow_le_pow_left (volume_small f) _)
  rw [← Nat.pow_two,← Nat.pow_mul]
  by_cases hn : n = 0
  · simp [hn]
  · exact Nat.pow_le_pow_right (by omega) (by decide)

theorem pointwise (r : Regular f d D) (s : Scale f B) (hc : Contracts f B q)
    (ht : 2*n^4 ≤ q^t) (x y : V n) :
    2 * gap (vol f * arrivals f B y t x) (B^t * deg f y) ≤ B^t := by
  have hp : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt
  have hq : 0 < q^t := Nat.lt_of_lt_of_le (Nat.mul_pos (by decide) (Nat.pow_pos hp)) ht
  let a := gap (vol f * arrivals f B y t x) (B^t * deg f y)
  have he : a^2 ≤ energy f (arrivals f B y t) := by
    unfold energy
    rw [stationary s]
    exact Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.lt_of_lt_of_le r.pos (r.low x)))
      (summand (mem x) (fun z => deg f z * gap (vol f * arrivals f B y t z) (B^t * deg f y)^2))
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [Nat.mul_pow]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hq : 0 < (q^t)^2)
  have bound := Nat.le_trans (Nat.mul_le_mul_left _ he) (iterate s hc y t)
  apply Nat.le_trans _ (Nat.le_trans (Nat.mul_le_mul_left (2^2) bound) _)
  · exact Nat.le_of_eq (by unfold a; ac_rfl)
  · exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul_right _ (enough f ht))

theorem reach_all (r : Regular f d D) (s : Scale f B) (hc : Contracts f B q)
    (ht : 2*n^4 ≤ q^t) (x y : V n) :
    B^t ≤ arrivals f B y t x * (32*n) := by
  have h := pointwise r s hc ht x y
  have l := Nat.le_mul_of_pos_right (B^t) (Nat.lt_of_lt_of_le r.pos (r.low y))
  have h' : B^t*d ≤ 2*(vol f * arrivals f B y t x) := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ (r.low y))
    unfold gap at h; omega
  apply Nat.le_of_mul_le_mul_right _ r.pos
  apply Nat.le_trans h'
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (Nat.le_trans (volume r) (Nat.mul_le_mul_left _ r.ratio))))
  exact Nat.le_of_eq (by rw [show 32 = 2*16 by decide]; ac_rfl)
end WalkMix
