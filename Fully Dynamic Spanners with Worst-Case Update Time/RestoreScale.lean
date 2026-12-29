import RestoreChance
namespace DynamicSpanners.Restore
open Finset

theorem scale {n K d m D x : ℕ} (kp : 0<K) (kk : K≤D) (dn : d≤n) (b : m≤n*D) :
    Budget n m K d D x * K * d^2 ≤
    3*D*n*d^2 + 4*K*n^2*x^2 := by
  have eq : threshold K d D = d := min_eq_left ((Nat.le_div_iff_mul_le kp).mpr
    ((Nat.mul_comm ..).le.trans (Nat.mul_le_mul_right d kk)))
  have cost : (n+2*m/K)*K ≤ 3*D*n := by
    rw [Nat.add_mul]
    apply (Nat.add_le_add (Nat.mul_le_mul_left n kk)
      ((Nat.div_mul_le_self ..).trans (Nat.mul_le_mul_left 2 b))).trans
    exact le_of_eq (by ring)
  have len : draws n x d * d ≤ 2*n*x := by
    have f : n/(d+1)*d ≤ n := (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans (Nat.div_mul_le_self ..)
    rw [draws,block,Nat.mul_assoc,Nat.succ_mul]
    exact (Nat.mul_le_mul_left _ (Nat.add_le_add f dn)).trans (le_of_eq (by ring))
  rw [Budget,eq,Nat.add_mul,Nat.add_mul]
  refine Nat.add_le_add (Nat.mul_le_mul_right _ cost) ?_
  calc
    _ = K*(draws n x d*d)^2 := by ring
    _ ≤ K*(2*n*x)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left len _)
    _ = _ := by ring

theorem absorbed {n K d m D x : ℕ} (kp : 0<K) (kk : K≤D) (dn : d≤n) (b : m≤n*D)
    (h : d^2 ≤ n*x^2) :
    Budget n m K d D x * K * d^2 ≤ 7*D*n^2*x^2 := by
  apply (scale kp kk dn b).trans
  apply (Nat.add_le_add (Nat.mul_le_mul_left _ h)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 kk)))).trans
  exact le_of_eq (by ring)

variable {V : Type*} [LinearOrder V] [Fintype V]
theorem count {G : Graph V} {d : ℕ} (deg : Degree G d) :
    G.card ≤ Fintype.card V*d := by
  have e : G = rows (out G) := by ext ⟨u,v⟩;simp [out]
  rw [e];exact rows_size deg

theorem version36 {G : Graph V} {D d x : ℕ} (b : Degree G D) (p : 0<D)
    (dn : d ≤ Fintype.card V) :
    let n := Fintype.card V
    Budget n G.card D d D x * d^2 ≤ 3*n*d^2 + 4*n^2*x^2 := by
  intro n
  apply Nat.le_of_mul_le_mul_left _ p
  calc
    _ = Budget n G.card D d D x * D * d^2 := by ring
    _ ≤ _ := (scale p le_rfl dn (count b)).trans (le_of_eq (by unfold n;ring))

end DynamicSpanners.Restore
