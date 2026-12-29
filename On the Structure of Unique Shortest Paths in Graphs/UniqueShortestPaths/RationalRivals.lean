import UniqueShortestPaths.Integral

/-! The remark after Theorem 3.5. The integer entries are those
of the *prescribed* path flows. A rival may initially be real. -/
noncomputable section
namespace UniqueShortestPaths
open Finset
open scoped Classical
variable {I V : Type*} [Fintype V] [Fintype I]

private theorem transform_incidence (g : ℝ →+ ℝ) (x : Vector V) (v : V) :
    incidence (fun e => g (x e)) v = g (incidence x v) := by
  simp only [incidence,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,Pi.smul_apply,
    Pi.sub_apply,smul_eq_mul,map_sum]
  apply sum_congr rfl
  intro e _
  simp only [unitV,Pi.single_apply]
  split_ifs <;> simp

/-- Preserve all positive entries and one nonzero difference, while
fixing 1. Applying the same additive map to every coordinate commutes
with the incidence and aggregate constraints. -/
theorem rational_rival (P : I → Path V) :
    ¬ Rigid (multiflow P) ↔ ∃ G : I → Vector V, Rival (multiflow P) G ∧
      G ≠ multiflow P ∧ ∀ i e, ∃ q : ℚ, G i e = q := by
  refine ⟨fun hn => ?_,fun ⟨G,hr,hd,_⟩ h => hd (h G hr)⟩
  unfold Rigid at hn
  push Not at hn
  obtain ⟨F,hr,hd⟩ := hn
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hd
  obtain ⟨e,he⟩ := Function.ne_iff.mp hi
  let δ := F i e - multiflow P i e
  have hδ : δ ≠ 0 := sub_ne_zero.mpr he
  let y : Option (Option (I × Arc V)) → ℝ
    | none => 1
    | some none => |δ|
    | some (some (j,a)) => F j a
  obtain ⟨f,n,hf,hp⟩ := clear_positive y (by
    rintro (_|(_|⟨j,a⟩))
    · exact zero_le_one
    · exact abs_nonneg _
    exact hr.1 j a)
  have hpos (j) (hj : 0 < y j) : 0 < f (y j) := by
    rw [hf]; exact_mod_cast hp j hj
  have ho : 0 < f 1 := hpos none zero_lt_one
  have ht : 0 < f |δ| := hpos (some none) (abs_pos.mpr hδ)
  have hnz : f δ ≠ 0 := by
    intro hz
    rcases le_total 0 δ with h|h
    · rw [abs_of_nonneg h,hz] at ht; exact lt_irrefl _ ht
    rw [abs_of_nonpos h,map_neg,hz,neg_zero] at ht
    exact lt_irrefl _ ht
  let g : ℝ →+ ℝ := {
    toFun x := f x / f 1
    map_zero' := by simp
    map_add' := by intros; simp [add_div] }
  have gone : g 1 = 1 := div_self ho.ne'
  have fix (j : I) (a : Arc V) : g (multiflow P j a) = multiflow P j a := by
    simpa [multiflow,gone] using flow_additive g 1 (P j) a
  have rat (j : I) (a : Arc V) :
      (f (F j a) / f 1) = ((n (some (some (j,a))) : ℚ) / n none : ℚ) := by
    change f (y (some (some (j,a)))) / f (y none) = _
    exact (congrArg₂ (fun x z : ℝ => x / z) (hf (some (some (j,a)))) (hf none)).trans
      (by simp)
  refine ⟨fun j a => g (F j a),⟨?_,?_,?_⟩,?_,fun j a => ⟨_,rat j a⟩⟩
  · intro j a
    change 0 ≤ f (y (some (some (j,a)))) / f 1
    exact div_nonneg ((hf (some (some (j,a)))).symm ▸
      (Nat.cast_nonneg (α := ℝ) (n (some (some (j,a)))))) ho.le
  · intro j
    funext v
    rw [transform_incidence,hr.2.1]
    rw [← transform_incidence]
    simp only [fix]
  · funext a
    have heq := congrArg (fun x : Vector V => g (x a)) hr.2.2
    simp only [Finset.sum_apply,map_sum,fix] at heq
    simpa only [Finset.sum_apply] using heq
  intro eq
  have h : g δ = 0 := by
    unfold δ
    rw [map_sub,fix]
    exact sub_eq_zero.mpr (congrFun (congrFun eq i) e)
  exact (div_ne_zero hnz ho.ne') h

end UniqueShortestPaths
