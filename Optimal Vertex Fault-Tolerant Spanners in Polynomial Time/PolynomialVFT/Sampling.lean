import PolynomialVFT.Design
noncomputable section
namespace PolynomialVFT
open SimpleGraph Finset VFTSpanners
open scoped ENNReal
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V]

variable [Fintype V] {f : ℕ} [NeZero f]
abbrev Draw (V : Type) (f : ℕ) := V → Fin (2*f)

def sample (r : Draw V f) : Finset V := univ.filter fun x => r x = 0
def force (e : Sym2 V) (r : Draw V f) := e.toFinset ∪ sample r
def trim (r : Draw V f) :=
  if f*(sample r).card ≤ 64*Fintype.card V then sample r else ∅

theorem count_congr {A : Type} [Fintype A] {P Q : A → Prop} (h : ∀ x, P x ↔ Q x) :
    count P = count Q := congrArg count (funext fun x => propext (h x))

def exchange (V : Type) [DecidableEq V] (m : ℕ) (v : V) :
    (V → Fin m) × Fin m ≃ (V → Fin m) × Fin m where
  toFun z := (Function.update z.1 v z.2,z.1 v)
  invFun z := (Function.update z.1 v z.2,z.1 v)
  left_inv := by intro z; simp [Function.update_idem,Function.update_eq_self]
  right_inv := by intro z; simp [Function.update_idem,Function.update_eq_self]

theorem add_point (v : V) (P : Finset V → Prop) :
    (2*f)*count (fun r : Draw V f => v ∈ sample r ∧ P (sample r)) =
      count (fun r : Draw V f => P (insert v (sample r))) := by
  let g := fun z : Draw V f × Fin (2*f) =>
    if v ∈ sample z.1 ∧ P (sample z.1) then 1 else (0 : ℕ)
  have he : ∀ r : Draw V f, sample (Function.update r v 0) = insert v (sample r) := by
    intro r
    ext x
    by_cases h : x = v
    · simp [sample,h]
    · simp [sample,h,Function.update_of_ne]
  calc
    _ = ∑ z, g z := by
      rw [Fintype.sum_prod_type,count_def,card_filter,mul_sum]
      simp [g]
      apply sum_congr rfl
      intro x _
      split <;> simp_all
    _ = ∑ z, g (exchange V (2*f) v z) := ((exchange V (2*f) v).sum_comp g).symm
    _ = _ := by
      rw [Fintype.sum_prod_type,count_def,card_filter]
      apply sum_congr rfl
      intro r _
      rw [sum_eq_single (0 : Fin (2*f))]
      · simp only [g,exchange,Equiv.coe_fn_mk,he,mem_insert_self,true_and]
      · intro a _ ha
        simp [exchange,g,sample,ha]
      · simp

theorem conditional (e : Sym2 V) (he : ¬e.IsDiag) (P : Finset V → Prop) :
    (2*f)^2*count (fun r : Draw V f => e.toFinset ⊆ sample r ∧ P (sample r)) =
      count (fun r : Draw V f => P (force e r)) := by
  revert he
  refine Sym2.ind ?_ e
  intro u v he
  have hne : u ≠ v := by simpa using he
  rw [pow_two,mul_assoc]
  have hh := add_point (f := f) u (fun S => v ∈ S ∧ P S)
  simp only [Sym2.toFinset_mk_eq,insert_subset_iff,singleton_subset_iff,and_assoc]
  rw [hh]
  simp only [mem_insert,hne.symm,false_or]
  rw [add_point (f := f) v (fun S => P (insert u S))]
  simp [force,Sym2.toFinset_mk_eq]

theorem marginal (v : V) :
    2*f * count (fun r : Draw V f => v ∈ sample r) = Fintype.card (Draw V f) := by
  simpa [count_def] using add_point (f := f) v (fun _ => True)

theorem avoidance (F : Finset V) (hF : F.card ≤ f) :
    Fintype.card (Draw V f) ≤ 2 * count (fun r : Draw V f => Disjoint F (sample r)) := by
  let P := fun (x : V) (r : Draw V f) => x ∈ sample r
  let bad := fun r => ∃ x ∈ F, P x r
  have h := Nat.mul_le_mul_left (2*f) (count_some F P)
  rw [mul_sum] at h
  simp only [P,marginal,sum_const,smul_eq_mul] at h
  have ht : 2*count bad ≤ Fintype.card (Draw V f) := by
    apply Nat.le_of_mul_le_mul_left _ (NeZero.pos f)
    unfold bad P
    nlinarith only [h,Nat.mul_le_mul_right (Fintype.card (Draw V f)) hF]
  have he : count (fun r => ¬bad r) = count (fun r : Draw V f => Disjoint F (sample r)) := by
    apply count_congr
    simp [bad,P,Finset.disjoint_left]
  have hh := count_not bad
  rw [he] at hh
  omega

theorem large_general (a : ℕ) (hf : f ≤ Fintype.card V) (e : Sym2 V) (he : ¬e.IsDiag) :
    a * count (fun r : Draw V f => 4*a*Fintype.card V < f*(force e r).card)
      ≤ Fintype.card (Draw V f) := by
  have hm : 2*f * (∑ r : Draw V f, (sample r).card) =
      Fintype.card V * Fintype.card (Draw V f) := by
    have h := sum_congr (s₁ := (univ : Finset V)) rfl fun x _ => marginal (f := f) x
    rw [← mul_sum,sum_const,card_univ,smul_eq_mul] at h
    simp only [count_def,card_filter] at h
    simp only [sample,card_filter]
    rw [sum_comm]
    simpa [sample] using h
  have he2 : e.toFinset.card = 2 := Sym2.card_toFinset_of_not_isDiag e he
  have hh := tail_count (fun r : Draw V f => f*(force e r).card) (4*a*Fintype.card V)
  have ht := sum_le_sum (s := (univ : Finset (Draw V f))) fun r _ =>
    Nat.mul_le_mul_left f (card_union_le e.toFinset (sample r))
  rw [he2,← mul_sum,← mul_sum,sum_add_distrib,sum_const,card_univ,smul_eq_mul] at ht
  rw [← mul_sum] at hh
  have hn : 0 < Fintype.card V := (NeZero.pos f).trans_le hf
  apply Nat.le_of_mul_le_mul_left _ hn
  unfold force at hh ⊢
  nlinarith only [hm,hh,ht,Nat.mul_le_mul_right (Fintype.card (Draw V f)) hf,
    Nat.zero_le (Fintype.card V * Fintype.card (Draw V f))]
theorem large_rare (hf : f ≤ Fintype.card V) (e : Sym2 V) (he : ¬e.IsDiag) :
    16 * count (fun r : Draw V f => 64*Fintype.card V < f*(force e r).card)
      ≤ Fintype.card (Draw V f) := large_general 16 hf e he
end PolynomialVFT
