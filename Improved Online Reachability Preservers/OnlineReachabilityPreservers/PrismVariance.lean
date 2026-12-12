import OnlineReachabilityPreservers.DualBoxIncidence

/-! Two positive weights suffice for an incidence triangle. The norm
equation need only hold modulo a prime larger than the weights and the
maximum squared distance, even when the weighted norms wrap around. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Prism
open Finset
variable {h a q u v : ℕ}

def energy (x : Fin h → ℕ) := ∑ j, (x j)^2

private def gap (x y : ℕ) := (x-y)^2 + (y-x)^2

private theorem cast_gap (x y : ℕ) :
    (gap x y : ZMod q) = ((x : ZMod q) - y)^2 := by
  rcases le_total x y with l | l
  · simp only [gap,Nat.sub_eq_zero_of_le l,Nat.cast_add,Nat.cast_pow,Nat.cast_zero,
      Nat.cast_sub l]
    ring
  simp only [gap,Nat.sub_eq_zero_of_le l,Nat.cast_add,Nat.cast_pow,Nat.cast_zero,
    Nat.cast_sub l]
  ring

private theorem step (r s i j k : ZMod q) (m : r*i+s*j = (r+s)*k) :
    r*s*(i-j)^2+((r+s)*k)^2 = (r+s)*(r*i^2+s*j^2) := by
  rw [← m]
  ring

theorem variance [Fact (Nat.Prime q)] {x y z : Fin h → ℕ}
    (fx : ∀ j, x j ≤ a) (fy : ∀ j, y j ≤ a)
    (room : h*a^2 < q) (hu : 0 < u) (hv : 0 < v) (wt : u+v < q)
    (coords : ∀ j, u*x j+v*y j = (u+v)*z j)
    (norm : u*energy x + v*energy y ≡ (u+v)*energy z [MOD q]) : x = z := by
  let D := ∑ j, gap (x j) (y j)
  have bound : D < q := by
    refine lt_of_le_of_lt ?_ room
    calc
      _ ≤ ∑ _ : Fin h, a^2 := by
        apply sum_le_sum
        intro j _
        have := fx j
        have := fy j
        rcases le_total (x j) (y j) with le|le
        · rw [gap,Nat.sub_eq_zero_of_le le,zero_pow (by decide : 2 ≠ 0),zero_add]
          exact Nat.pow_le_pow_left (by omega) _
        rw [gap,Nat.sub_eq_zero_of_le le,zero_pow (by decide : 2 ≠ 0),add_zero]
        exact Nat.pow_le_pow_left (by omega) _
      _ = _ := by simp
  have m (j) : (u:ZMod q)*x j + (v:ZMod q)*y j = (u+v:ZMod q)*z j := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ZMod q) (coords j)
  have modn := (ZMod.natCast_eq_natCast_iff _ _ q).mpr norm
  push_cast at modn
  have identity : (u:ZMod q)*v*D + (u+v:ZMod q)^2 * energy z =
      (u+v:ZMod q)*((u:ZMod q)*energy x + (v:ZMod q)*energy y) := by
    unfold D energy
    push_cast
    simp only [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [cast_gap,← mul_pow]
    exact step _ _ _ _ _ (m j)
  rw [modn,← mul_assoc,← sq] at identity
  have zero := add_right_cancel (identity.trans (zero_add _).symm)
  have nz (c : ℕ) (hc : 0 < c) (le : c < q) : (c : ZMod q) ≠ 0 := by
    intro e
    exact hc.ne' ((ZMod.val_natCast_of_lt le).symm.trans (by rw [e,ZMod.val_zero]))
  have vanish := (mul_eq_zero.mp zero).resolve_left (mul_ne_zero (nz u hu (by omega)) (nz v hv (by omega)))
  have flat : D = 0 := by
    rw [← ZMod.val_natCast_of_lt bound,vanish,ZMod.val_zero]
  funext j
  have sep := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp flat j (mem_univ _)
  have same : x j = y j := by
    simp [gap] at sep
    omega
  apply Nat.eq_of_mul_eq_mul_left (show 0 < u+v by omega)
  rw [← coords j,add_mul,same]

end OnlineReachabilityPreservers.Prism
