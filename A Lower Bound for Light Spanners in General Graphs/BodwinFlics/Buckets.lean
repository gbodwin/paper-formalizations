import BodwinFlics.Statements
/-! §2.1. Equitable splitting of the incident edges. The number of
replicas is one more than the quotient by a fixed degree bound. -/
namespace BodwinFlics
variable {a m d : ℕ}

def replicas (m d : ℕ) := m / d + 1

theorem split_capacity (hd : 0 < d) : m ≤ d * replicas m d :=
  (Nat.lt_mul_div_succ m hd).le

theorem split_floor (hm : a ≤ m) (ha : 2*a ≤ d) :
    a * replicas m d ≤ m := by
  by_cases h : m < d
  · simp [replicas,Nat.div_eq_of_lt h,hm]
  by_cases hz : d = 0
  · have : a = 0 := by omega
    simp [this]
  have h1 : 1 ≤ m / d := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  calc
    a * replicas m d ≤ a * (2*(m/d)) := Nat.mul_le_mul_left _ (by unfold replicas; omega)
    _ = 2*a * (m/d) := by ring
    _ ≤ d * (m/d) := Nat.mul_le_mul_right _ ha
    _ ≤ m := Nat.mul_div_le m d

variable {I : Type*} [Fintype I]

noncomputable def groupIndex (d : ℕ) (x : I) : Fin (replicas (Fintype.card I) d) :=
  ⟨(Fintype.equivFin I x).val % replicas (Fintype.card I) d,
    Nat.mod_lt _ (Nat.succ_pos _)⟩

theorem group_upper (hd : 0 < d) (i : Fin (replicas (Fintype.card I) d)) :
    Fintype.card {x : I // groupIndex d x = i} ≤ d := by
  let r := replicas (Fintype.card I) d
  have hr : 0 < r := Nat.succ_pos _
  let f : {x : I // groupIndex d x = i} → Fin d := fun x =>
    ⟨(Fintype.equivFin I x.val).val / r, (Nat.div_lt_iff_lt_mul hr).mpr
      ((Fintype.equivFin I x.val).isLt.trans_le (split_capacity hd))⟩
  have hin : Function.Injective f := by
    intro x y he
    have he₁ : (Fintype.equivFin I x.val).val % r = (Fintype.equivFin I y.val).val % r :=
      congrArg Fin.val (x.property.trans y.property.symm)
    have he₂ : (Fintype.equivFin I x.val).val / r = (Fintype.equivFin I y.val).val / r :=
      congrArg Fin.val he
    apply Subtype.ext
    apply (Fintype.equivFin I).injective
    apply Fin.ext
    exact (Nat.mod_add_div _ r).symm.trans
      ((congrArg₂ (· + ·) he₁ (congrArg (r * ·) he₂)).trans (Nat.mod_add_div _ r))
  simpa using Fintype.card_le_of_injective f hin

theorem group_lower (hm : a ≤ Fintype.card I) (ha : 2*a ≤ d)
    (i : Fin (replicas (Fintype.card I) d)) :
    a ≤ Fintype.card {x : I // groupIndex d x = i} := by
  let r := replicas (Fintype.card I) d
  have hr : 0 < r := Nat.succ_pos _
  let pos : Fin a → Fin (Fintype.card I) := fun t =>
    ⟨i.val + r*t.val, by
      have hi : i.val < r := i.isLt
      have hh := Nat.mul_le_mul_right r (show t.val+1 ≤ a from t.isLt)
      rw [Nat.add_mul,one_mul,mul_comm t.val] at hh
      exact lt_of_lt_of_le (by omega : i.val + r*t.val < a*r) (split_floor hm ha)⟩
  let f : Fin a → {x : I // groupIndex d x = i} := fun t =>
    ⟨(Fintype.equivFin I).symm (pos t),by
      apply Fin.ext
      simp only [groupIndex, Equiv.apply_symm_apply]
      change (i.val + r*t.val) % r = i.val
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.isLt]⟩
  have hin : Function.Injective f := by
    intro x y he
    have hh := (Fintype.equivFin I).symm.injective (show
      (Fintype.equivFin I).symm (pos x) = (Fintype.equivFin I).symm (pos y) from
      congrArg Subtype.val he)
    have heq : i.val + r*x.val = i.val + r*y.val := congrArg Fin.val hh
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hr (Nat.add_left_cancel heq))
  simpa using Fintype.card_le_of_injective f hin

end BodwinFlics
