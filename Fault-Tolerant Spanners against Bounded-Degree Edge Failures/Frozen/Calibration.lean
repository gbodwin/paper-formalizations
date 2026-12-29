prelude
import Sparsify
namespace LocalGraph
variable {n b k N : Nat}

theorem calibration (w : Window n b k) :
    n ≤ width b k*b ∧ width b k*b ≤ 5*n ∧ width b k ≤ 17*(b*k) := by
  have hb := Nat.le_mul_of_pos_left k w.bp
  have hx : width b k ≤ 17*(b*k) := by unfold width; rw [Nat.mul_assoc]; omega
  have hy : 16*(b*k) ≤ width b k := by unfold width; rw [Nat.mul_assoc]; omega
  have eq (c : Nat) : c*(b*k)*b = c*(b*b)*k := by ac_rfl
  have hu := Nat.mul_le_mul_right b hx
  have hl := Nat.mul_le_mul_right b hy
  rw [eq,Nat.mul_assoc 17] at hu
  rw [eq,Nat.mul_assoc 16] at hl
  have lo := w.low
  have hi := w.high
  rw [Nat.mul_assoc 4] at lo
  rw [Nat.mul_assoc 8] at hi
  exact ⟨by omega,by omega,hx⟩

theorem dense_needed (w : Window n b k) :
    32*n*k ≤ width b k * width b k := by
  have h : 16*b*k ≤ width b k := Nat.le_add_right _ _
  apply Nat.le_trans _ (Nat.mul_le_mul h h)
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ w.high))
  exact Nat.le_of_eq (by rw [show 32 = 2*16 by decide,show 16 = 2*8 by decide]; ac_rfl)

theorem host_denominator (w : Window n b k) {a : Nat}
    (h : N ≤ a*width b k*b) : N ≤ 5*a*n := by
  apply Nat.le_trans h
  rw [Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (calibration w).2.1) (Nat.le_of_eq (by ac_rfl))

theorem outside {r : Nat} (hr : 0 < r) (w : Window (r^5) b k) (he : width b k = r^2) :
    False := by
  have h := dense_needed w
  rw [he,← Nat.pow_add,show 2+2=4 by decide] at h
  have hp : 0 < r^5 := Nat.pow_pos hr
  have hm : r^4 ≤ r^5 := Nat.pow_le_pow_right hr (by decide)
  have hi := Nat.le_trans (Nat.le_mul_of_pos_right (32*r^5) w.kp) h
  omega

theorem dense_example {r : Nat} (hr : 16 ≤ r) :
    let n := 128*r^6
    let N := r^8
    let b := 4*r^2
    let k := r^2
    let f := 64*r^2+1
    Window n b k ∧ n ≤ N ∧ width b k = f*r^2 ∧ f*r^4 < n-1 ∧
    (r^2)^4 = N ∧ (r^4)^2 = N := by
  intro n N b k f
  have h2 : 256 ≤ r^2 := Nat.pow_le_pow_left hr 2
  have h6 : 1 ≤ r^6 := Nat.pow_pos (by omega)
  have eq : (b*b)*k = 16*r^6 := by
    unfold b k
    rw [show 16 = 4*4 by decide, show 6 = 2+2+2 by decide,Nat.pow_add,Nat.pow_add]
    ac_rfl
  refine ⟨⟨by unfold b; omega,⟨2*r^2,by unfold b; omega⟩,by unfold k; omega,?_,?_⟩,
    ?_,?_,?_,by rw [← Nat.pow_mul],by rw [← Nat.pow_mul]⟩
  · rw [Nat.mul_assoc 4,eq]; unfold n; omega
  · rw [Nat.mul_assoc 8,eq]; unfold n; omega
  · unfold n N
    rw [show 8 = 2+6 by decide,Nat.pow_add]
    exact Nat.mul_le_mul_right _ (by omega)
  · unfold width b k f
    rw [Nat.add_mul,Nat.one_mul,← Nat.mul_assoc 16 4]
  · unfold f n
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,← Nat.pow_add,show 2+4=6 by decide]
    have h : r^4 ≤ r^6 := Nat.pow_le_pow_right (by omega) (by decide)
    omega

theorem dyadic {i : Nat} (hi : 5 ≤ i) :
    8*(((2^i)^8).log2+1)+2 ≤ (2^i)^2 := by
  have h : ((2^i)^8).log2 < i*8+1 := by
    rw [← Nat.pow_mul]
    apply (Nat.log2_lt (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 2)))).mpr
    rw [Nat.pow_succ]; have := Nat.pow_pos (n := i*8) (by decide : 0 < 2); omega
  have g : 8*(i*8+1)+2 ≤ (2^i)^2 := by
    clear h
    induction hi with
    | refl => decide
    | @step j hj ih =>
      rw [Nat.pow_succ 2 j,Nat.mul_pow,show 2^2=4 by decide]
      have aux : 5 ≤ j := hj
      omega
  omega
end LocalGraph
