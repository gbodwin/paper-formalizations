import VFTEmulators.SingleUse
namespace VFTEmulators.Stream
open Finset Live Length
open scoped Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]

def avg (p : I → ℚ) := (∑ x, p x) / Fintype.card I
def ind (p : Prop) : ℚ := if p then 1 else 0

theorem average_const [Nonempty I] (x : ℚ) : avg (fun _ : I => x) = x := by
  simp only [avg,sum_const,card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity)

theorem average_le {p q : I → ℚ} (h : ∀ i, p i ≤ q i) : avg p ≤ avg q :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

theorem average_linear (p : I → ℚ) (c a : ℚ) [Nonempty I] :
    avg (fun i => c + a*p i) = c + a*avg p := by
  have z := average_const (I := I) c
  unfold avg at *
  rw [sum_add_distrib,add_div,z,← mul_sum,mul_div_assoc]

theorem resample (p : I → ℚ) (f : I → J → I) (g : I → J → J)
    (inv : Function.Involutive (fun z : I × J => (f z.1 z.2,g z.1 z.2))) [Nonempty J] :
    avg (fun x => avg (fun y => p (f x y))) = avg p := by
  have h := Equiv.sum_comp (Equiv.ofBijective _ inv.bijective) (fun z : I × J => p z.1)
  change ∑ z : I × J, p (f z.1 z.2) = _ at h
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  unfold avg
  simp only [div_eq_mul_inv,← sum_mul]
  rw [h,sum_mul]
  have v := fun x => average_const (I := J) (p x)
  simp only [avg,div_eq_mul_inv] at v
  simp_rw [v]

theorem marginal [Nonempty I] [Nonempty J] (p : J → ℚ) (read : I → J) (write : I → J → I)
    (law : ∀ x y, read (write x y) = y) (back : ∀ x y, write (write x y) (read x) = x) :
    avg (fun x => p (read x)) = avg p := by
  have h := resample (fun x => p (read x)) write (fun x _ => read x)
    (by intro z;exact Prod.ext (back ..) (law ..))
  simp only [law,average_const] at h
  exact h.symm

theorem average_prod [Nonempty I] [Nonempty J] (p : I → ℚ) :
    avg (fun z : I × J => p z.1) = avg p :=
  marginal p Prod.fst (fun z x => (x,z.2)) (fun _ _ => rfl) (fun _ _ => rfl)

theorem average_snd [Nonempty I] [Nonempty J] (p : J → ℚ) :
    avg (fun z : I × J => p z.2) = avg p :=
  marginal p Prod.snd (fun z y => (z.1,y)) (fun _ _ => rfl) (fun _ _ => rfl)

theorem avg_bool [Nonempty I] (p : I → Bool) (r : Bool → ℚ) :
    avg (fun i => r (p i)) =
    r false + (r true - r false)*avg (fun i => ind (p i = true)) := by
  rw [← average_linear]
  congr 1;funext i;cases p i <;> simp [ind]

theorem avg_event (p : I → Prop) [DecidablePred p] :
    avg (fun i => ind (p i)) = ((univ.filter p).card : ℚ)/Fintype.card I := by
  rw [card_filter];simp only [avg,ind,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero];congr;funext x;by_cases h : p x <;> simp [h]

theorem avg_cut {m D : ℕ} (le : m ≤ D) :
    avg (fun x : Fin D => ind (x.val < m)) = (m:ℚ)/D := by
  let s := univ.filter (fun x : Fin D => x.val < m)
  have eq : s.card = m := by
    rw [← card_fin m]
    exact card_bij (fun i h => (⟨i.val,(mem_filter.mp h).2⟩ : Fin m)) (fun _ _ => mem_univ _)
      (fun _ _ _ _ e => Fin.ext (congrArg (Fin.val (n := m)) e))
      (fun i _ => ⟨⟨i.val,i.isLt.trans_le le⟩,mem_filter.mpr ⟨mem_univ _,i.isLt⟩,rfl⟩)
  rw [avg_event,Fintype.card_fin,eq]

theorem miss_rate [DecidableEq I] {D : ℕ} (hd : 0 < D) (S : Finset I) :
    avg (fun u : I → Fin D => ind (failAll S u = true)) =
    ((D:ℚ) - 1)^S.card / (D:ℚ)^S.card := by
  let : NeZero D := ⟨hd.ne'⟩
  induction S using Finset.induction_on with
  | empty => simp [failAll,ind,average_const]
  | @insert i s no ih =>
    let P := fun u : I → Fin D => ind (failAll (insert i s) u = true)
    have point (u : I → Fin D) :
        avg (fun x => P (Function.update u i x)) =
        ((D:ℚ)-1)/D * ind (failAll s u = true) := by
      have eq (x : Fin D) : P (Function.update u i x) =
          1*ind (failAll s u = true) + (-ind (failAll s u = true))*ind (x.val < 1) := by
        have a : (∀ j ∈ s, (Function.update u i x j).val ≠ 0) ↔ ∀ j ∈ s, (u j).val ≠ 0 :=
          forall_congr' fun j => forall_congr' fun m => by
            rw [Function.update_of_ne (show j ≠ i from fun eq => no (eq ▸ m))]
        simp only [P,failAll,decide_eq_true_eq,forall_mem_insert,Function.update_self,a]
        by_cases z : x.val = 0
        · simp [ind,z]
        simp [ind,z,show ¬x.val < 1 by omega]
      simp_rw [eq]
      rw [average_linear,avg_cut hd]
      push_cast
      have dp : (D:ℚ) ≠ 0 := by positivity
      field_simp
      ring
    change avg P = _
    rw [← resample P (fun u => Function.update u i) (fun u _ => u i) (by intro z;simp)]
    simp_rw [point]
    have eq := average_linear (fun u : I → Fin D => ind (failAll s u = true)) 0 (((D:ℚ)-1)/D)
    simp only [zero_add] at eq
    rw [eq,ih,card_insert_of_notMem no,pow_succ,pow_succ]
    ring
end
end VFTEmulators.Stream
