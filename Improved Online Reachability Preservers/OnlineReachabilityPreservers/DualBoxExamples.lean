import OnlineReachabilityPreservers.DualBoxLiteral

/-! The new orientation strictly extends the old union of density tests. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.DualBox
open Finset
local notation "Before" => SourceAudit.BeforeIn

private theorem outside (w : ℕ) (large : 512 < w) :
    ¬ LiftedPowerRange (w^20) (w^15) (w^21) := by
  rintro ⟨h,pos,test⟩
  let D := (h+1)*(h+2)
  let u := 2*h+2
  let v := h*(h+2)
  have strict : (2^6)^D < w^D :=
    Nat.pow_lt_pow_left (by norm_num; omega) (by unfold D; positivity)
  have gap : D + (20*u)*6 + (15*v)*6 ≤ (21*D)*6 := by
    unfold D u v
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    nlinarith
  have positive : 0 < w := by omega
  apply (not_lt_of_ge (Nat.pow_le_pow_left test 6))
  calc
    _ = (2^6)^D * w^((20*u)*6) * w^((15*v)*6) := by
      rw [mul_pow,mul_pow,← pow_mul (2:ℕ),mul_comm _ 6,pow_mul (2:ℕ) 6]
      simp only [D,u,v,pow_mul]
    _ < w^D * w^((20*u)*6) * w^((15*v)*6) :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right strict (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [← pow_add,← pow_add,← pow_mul w 21,← pow_mul]
      exact Nat.pow_le_pow_right positive gap

/-- Real distinct full-three inputs of mass w²¹ on the reversed budgets.
None pass the old power test, even with arbitrary dimension. -/
theorem examples (w : ℕ) (large : 512 < w) :
    let n := w^20
    let p := w^15
    ∃ paths : Fin p → List (Fin n), Function.Injective paths ∧
      (∀ i, paths i ≠ [] ∧ (paths i).Nodup ∧ (paths i).length = w^6) ∧
      (∀ v, (occurrences (fun i => (paths i).toFinset) v).card = w) ∧
      BridgeFree (Before paths) 3 ∧
      let M := ∑ i, (paths i).length
      M = w^21 ∧ 8*max n p < M ∧ 512*(n*p)^3*max n p < M^6 ∧
      ¬ LiftedPowerRange n p M ∧ LiftedPowerRange p n M := by
  intro n p
  have pos : 0 < w := by omega
  obtain ⟨fits,size⟩ := lifted_box_third_dimension_size w pos
  have many : 2 ≤ w^6 := (by omega : 2 ≤ w).trans (Nat.le_self_pow (by decide) _)
  have family := rows (w := w) (by omega) many fits size
  rw [show w^6*w^14 = n by unfold n; ring,show w*w^14 = p by unfold p; ring] at family
  obtain ⟨paths,inj,valid,free,mass,deg,_⟩ := family
  have ne (i) : paths i ≠ [] := by
    intro empty
    have eq := (valid i).2
    rw [empty,List.length_nil] at eq
    omega
  refine ⟨paths,inj,fun i => ⟨ne i,valid i⟩,deg,free,?_⟩
  have eq : (∑ i, (paths i).length) = w^21 := mass.trans (by unfold p; ring)
  have le : p ≤ n := Nat.pow_le_pow_right pos (by decide : 15 ≤ 20)
  dsimp only
  rw [eq,max_eq_left le]
  refine ⟨rfl,?_,?_,outside w large,3,by decide,?_⟩
  · unfold n
    convert Nat.mul_lt_mul_of_pos_right (by omega : 8 < w) (by positivity : 0 < w^20) using 1
    ring
  · unfold n p
    convert Nat.mul_lt_mul_of_pos_right large (by positivity : 0 < w^125) using 1 <;> ring
  · rw [mul_assoc]
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by positivity))
    unfold n p
    exact le_of_eq (by ring)

end OnlineReachabilityPreservers.DualBox
