import Weighted.Order
namespace Directed.Weighted
open Finset
variable {V K : Type} [Fintype V] [LinearOrder V]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]
  {s : K} {n N A : ℕ} (G : V → V → Prop) [DecidableRel G] {c w : V → K}

@[instance_reducible]
def serialDec (m : V → ℕ) : DecidableRel (series G m) :=
  fun x y => by unfold series; infer_instance

def unit (u : V → K) (C : ℕ) : Plan (Finset V) :=
  if ∑ x, u x < 1 then .pure ∅
  else if (Fintype.card V:K) ≤ ∑ x, u x then .pure univ
  else
    let k := (∑ x, u x)/(Fintype.card V:K)
    let m := fun x => ⌊u x/k⌋₊+1
    letI := copyOrder m
    letI := serialDec G m
    (uniform (series G m) k C).map (fun Y => Y.image Sigma.fst)

theorem unit_spec (C : ℕ) (cap : Cap N A) (hn : 1 ≤ n)
    (low : n ≤ Fintype.card V) (up : 2*Fintype.card V ≤ N)
    (hu : ∀ x, 0 ≤ w x) (hs : 1 ≤ s) (hW : 2*∑ x, w x ≤ s^2) :
    Good C n N (unit G w C) (Cuts G w)
      (fun X => (X.card:K) ≤ (∑ x, w x)*(2*(A*s))) := by
  have s0 : 0<s := by linarith
  have a1 : (1:K) ≤ A := by exact_mod_cast (show 1 ≤ A by have := cap.1; omega)
  have ha := one_le_mul_of_one_le_of_one_le a1 hs
  have ha0 := zero_le_one.trans ha
  have hpos : 0 ≤ ∑ x, w x := sum_nonneg fun x _ => hu x
  unfold unit
  split
  next h => exact Good.pure (small_total hu h G) (by simp only [card_empty,Nat.cast_zero]; positivity)
  next h =>
    have h1 := le_of_not_gt h
    have htot : 0 < ∑ x, w x := zero_lt_one.trans_le h1
    split
    next hb =>
      refine Good.pure ?_ ?_
      · intro a b hf S he
        obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr (show S ≠ ∅ by
          rintro rfl
          exact one_pos.not_ge (by simpa only [sum_empty] using hf ∅ he : (1:K) ≤ 0))
        exact ⟨x,hx,mem_univ _⟩
      rw [card_univ]
      exact hb.trans (le_mul_of_one_le_right hpos (by linarith))
    next hb =>
      have hlt := lt_of_not_ge hb
      let Z : K := Fintype.card V
      have hZ : 0 < Z := htot.trans hlt
      let k : K := (∑ x, w x) / Z
      have hk : 0 < k := div_pos htot hZ
      have e : Z * k = ∑ x, w x := mul_div_cancel₀ _ hZ.ne'
      let m : V → ℕ := fun x => ⌊w x / k⌋₊ + 1
      have hm : ∀ x, 0 < m x := fun _ => Nat.succ_pos _
      have lo : ∀ x, w x ≤ (m x : K) * k := by
        intro x
        rw [← div_le_iff₀ hk]
        simpa only [m,Nat.cast_add,Nat.cast_one] using (Nat.lt_floor_add_one (w x / k)).le
      have hi : ∀ x, (m x : K) * k ≤ w x + k := by
        intro x
        simp only [m,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
        exact add_le_add_left ((le_div_iff₀ hk).mp (Nat.floor_le (div_nonneg (hu x) hk.le))) _
      let M : K := Fintype.card (Copies m)
      have hes : M * k = ∑ x, (m x : K) * k := by
        unfold M
        rw [copies_size,Nat.cast_sum,sum_mul]
      have hlo : 1 ≤ M*k := h1.trans ((sum_le_sum fun x _ => lo x).trans_eq hes.symm)
      have hhi : M*k ≤ 2 * ∑ x, w x := by
        rw [hes]
        refine (sum_le_sum (fun x _ => hi x)).trans ?_
        rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,show (Fintype.card V : K)*k = _ from e]
        exact le_of_eq (by ring)
      have hsize : Fintype.card (Copies m) ≤ 2*Fintype.card V := by
        apply (Nat.cast_le (α := K)).mp
        push_cast
        apply le_of_mul_le_mul_right _ hk
        rw [mul_assoc]
        exact hhi.trans_eq (by rw [← e])
      let _ := copyOrder m
      let _ := serialDec G m
      have g := uniform_spec (series G m) C cap hn (low.trans (copy_lower m hm))
        (hsize.trans up) hk hlo hs (hhi.trans hW)
      apply Good.map (f:=fun Y => Y.image Sigma.fst) g
      · intro Y hy a b hf S hl
        have hne : a ≠ b := by
          rintro rfl
          exact one_pos.not_ge (by simpa only [sum_empty] using hf ∅ (.refl a) : (1 : K) ≤ 0)
        obtain ⟨y,hy',hmem⟩ := hy _ _ (far_series hm hk.le lo hf) _ (lift_series hm hl hne)
        exact ⟨y.1,(mem_sigma.mp hy').1,mem_image_of_mem Sigma.fst hmem⟩
      intro Y _ hY
      exact (Nat.cast_le.mpr card_image_le).trans (hY.trans
        ((mul_le_mul_of_nonneg_right hhi ha0).trans_eq (by ring)))
end Directed.Weighted
