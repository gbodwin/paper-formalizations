import SubsetFT.CoreRepair
import SubsetFT.OrientationGap
namespace SubsetFT.LeafCore
open Scale Select Review Uniform Rect
variable {n L : Nat} {p s t u v x : Fin n} {G : Rel n} {l R : Hit.V n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A}

/-- At the integer optimum in lines 689–696 we can afford even a
constant multiple of the usual logarithmic sample and still miss a
leaf. The estimate works for any given constant and size threshold. -/
theorem parameters (C N : Nat) :
    ∃ (n : Nat) (p : Fin n),
      let L := cutoff n (1*(leaves p).length) n
      N < n ∧ 2 ≤ L ∧ L+2 < p.val ∧ 2*(p.val+1) < n ∧
      C*height n*(n/L+1) < (leaves p).length ∧
      sampleSize n 1 L < (leaves p).length := by
  obtain ⟨k,b,_,grow⟩ := Suffix.large (C+18) (N+10)
  let n := k^3
  have pk : 0 < k := by omega
  have big : 100*k ≤ n := by
    have z := Nat.mul_le_mul_right k (Nat.pow_le_pow_left (show 10 ≤ k by omega) 2)
    rwa [show n = k^2*k by rfl]
  let p : Fin n := ⟨n/3,by omega⟩
  let m := (leaves p).length
  have val : p.val = n/3 := rfl
  have many : n < 2*m ∧ m ≤ n := by unfold m;rw [(targets p).2.1];omega
  let L := cutoff n (1*m) n
  obtain ⟨_,top,maximal⟩ := cutoff_spec n (1*m) n
  have lo : k ≤ L := maximal k (by omega)
    (Nat.mul_le_mul_right (k^3) (show 1*m ≤ n by omega))
  have hi : L ≤ 2*k := by
    apply Nat.le_of_not_gt
    intro bad
    have z := Nat.mul_le_mul_left (1*m) (Nat.pow_le_pow_left (Nat.le_of_lt bad) 3)
    rw [Nat.mul_pow,← Nat.mul_assoc] at z
    have r : (1*m)*2^3*n ≤ n*n := Nat.le_trans z top
    have := Nat.le_of_mul_le_mul_right r (by omega : 0 < n)
    omega
  have div : n/L ≤ k^2 := by
    have r := Nat.div_mul_le_self n L
    have h := Nat.le_trans (Nat.mul_le_mul_left (n/L) lo) r
    exact Nat.le_of_mul_le_mul_right (show n/L*k ≤ k^2*k from h) pk
  have sq : 1 ≤ k^2 := Nat.pow_pos pk
  have hh : height n ≤ (height n)^2 := by
    simpa using Nat.pow_le_pow_right (show 0 < height n by unfold height;omega)
      (show 1 ≤ 2 by decide)
  have limit : ∀ d, d ≤ (C+18)*height n → d*(n/L+1) < m := by
    intro d h
    have g : d ≤ (C+18)*(height n)^2 := Nat.le_trans h (Nat.mul_le_mul_left _ hh)
    change 9*((C+18)*height n^2) < k at grow
    have r := Nat.mul_lt_mul_of_pos_right (show 4*d < k by omega) (by omega : 0 < k^2)
    have s := Nat.mul_le_mul_left d (show n/L+1 ≤ 2*k^2 by omega)
    rw [Nat.mul_assoc 4,Nat.mul_comm k (k^2)] at r
    rw [Nat.mul_left_comm] at s
    change 4*(d*k^2) < n at r
    omega
  have h := logCost n 1
  rw [Nat.mul_comm (height n)] at h
  have bill : 2*rounds n 1 ≤ (C+18)*height n := by rw [Nat.add_mul];omega
  exact ⟨n,p,by omega,by change 2 ≤ L;omega,by change L+2 < p.val;omega,by omega,
    limit _ (Nat.mul_le_mul_right _ (by omega)),Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (limit _ bill)⟩

end SubsetFT.LeafCore
