import PolynomialVFT.Word
noncomputable section
namespace PolynomialVFT
namespace Separate
open Finset
attribute [local instance] Classical.propDecidable
variable {q m B : ℕ} [NeZero q] {I : Type} [Fintype I] {V : Type} [Fintype V]


def active (rank : V ≃ Fin (Fintype.card V)) (h : I → V → ZMod q) (m B : ℕ) :=
  ∀ x y, x ≠ y → m ≤ (rank x).val/q → m ≤ (rank y).val/q →
    B*q*count (fun i => h i x = h i y) ≤ (B+1)*Fintype.card I

def mark (rank : V ≃ Fin (Fintype.card V)) (h : Word m q → V → ZMod q)
    (j : Word m q × ZMod q) (x : V) :=
  if hx : (rank x).val/q < m then j.1 ⟨_,hx⟩ + ((rank x).val : ZMod q)
  else j.2 + h j.1 x

variable (rank : V ≃ Fin (Fintype.card V)) (h : Word m q → V → ZMod q)

theorem local_mark (hl : Local rank h) : Local rank (mark rank h) := by
  intro j x y he hh
  unfold mark at hh
  by_cases hx : (rank x).val/q < m
  · have hy : (rank y).val/q < m := he ▸ hx
    rw [dite_eq_left hx,dite_eq_left hy,show (⟨_,hx⟩ : Fin m) = ⟨_,hy⟩ from Fin.ext he] at hh
    exact low_eq rank he (add_left_cancel hh)
  · have hy : ¬ (rank y).val/q < m := he ▸ hx
    rw [dite_eq_right hx,dite_eq_right hy] at hh
    exact hl _ x y he (add_left_cancel hh)

theorem recover (hn : m*q < Fintype.card V) : Function.Injective (mark rank h) := by
  rintro ⟨w,b⟩ ⟨z,c⟩ he
  have hz : w = z := by
    funext i
    have hi : i.val*q < Fintype.card V :=
      (Nat.mul_le_mul_right q i.isLt.le).trans_lt hn
    have ht := congrFun he (rank.symm ⟨_,hi⟩)
    simpa [mark,Nat.mul_div_cancel _ (NeZero.pos q),i.isLt] using ht
  subst z
  have ht := congrFun he (rank.symm ⟨_,hn⟩)
  exact Prod.ext rfl (by simpa [mark,Nat.mul_div_cancel _ (NeZero.pos q)] using ht)

theorem mix {x y : V} (hx : (rank x).val/q < m) (hy : m ≤ (rank y).val/q) :
    q*count (fun j => mark rank h j x = mark rank h j y) ≤
      Fintype.card (Word m q × ZMod q) := by
  rw [count_prod,Fintype.card_prod,ZMod.card,mul_comm q]
  apply Nat.mul_le_mul_right
  apply le_trans (b := ∑ _w : Word m q, (1 : ℕ))
  · apply sum_le_sum
    intro w _
    let z := w ⟨_,hx⟩ + ((rank x).val : ZMod q) - h w y
    rw [count_def,← card_singleton z]
    apply card_le_card
    intro a ha
    apply mem_singleton.mpr
    apply eq_sub_iff_add_eq.mpr
    simpa only [mark,dite_eq_left hx,dite_eq_right (not_lt.mpr hy)] using (mem_filter.mp ha).2.symm
  · simp

theorem clone (P : Word m q → Prop) :
    count (fun z : Word m q × ZMod q => P z.1) = count P * q := by
  rw [count_prod]
  have he (w : Word m q) : count (fun _ : ZMod q => P w) = if P w then q else 0 := by
    by_cases hh : P w <;> simp [count,hh,ZMod.card]
  simp only [he]
  rw [← sum_filter,sum_const,smul_eq_mul]
  unfold count
  congr!

theorem lift_bound {P : Word m q → Prop} {Q : Word m q × ZMod q → Prop}
    (he : ∀ w b, Q (w,b) ↔ P w) (hc : B*q*count P ≤ (B+1)*Fintype.card (Word m q)) :
    B*q*count Q ≤ (B+1)*Fintype.card (Word m q × ZMod q) := by
  rw [count_congr (Q := fun z => P z.1) (fun z => he z.1 z.2),clone,
    Fintype.card_prod,ZMod.card,← mul_assoc,← mul_assoc]
  exact Nat.mul_le_mul_right _ hc

theorem marker_good (hl : Local rank h) (ha : active rank h m B) : Good (mark rank h) B := by
  intro x y hxy
  by_cases he : (rank x).val/q = (rank y).val/q
  · have hn (j) : mark rank h j x ≠ mark rank h j y :=
      fun heq => hxy (local_mark rank h hl j _ _ he heq)
    simp [count,hn]
  by_cases hx : (rank x).val/q < m
  · by_cases hy : (rank y).val/q < m
    · have hn : (⟨_,hx⟩ : Fin m) ≠ ⟨_,hy⟩ := fun h => he (congrArg Fin.val h)
      apply lift_bound (P := fun w => w ⟨_,hx⟩ + ((rank x).val : ZMod q) =
        w ⟨_,hy⟩ + ((rank y).val : ZMod q))
      · intros; simp [mark,hx,hy]
      exact good_exact B (word_bound hn _ _)
    · exact good_exact B (mix rank h hx (le_of_not_gt hy))
  · by_cases hy : (rank y).val/q < m
    · rw [count_congr (Q := fun j => mark rank h j y = mark rank h j x) (fun _ => eq_comm)]
      exact good_exact B (mix rank h hy (le_of_not_gt hx))
    apply lift_bound _ (ha x y hxy (le_of_not_gt hx) (le_of_not_gt hy))
    intros; simp [mark,hx,hy]

def vector (w : Word m q) := Vector.ofFn (fun i => (w i).val)

theorem fit (w : Word m q) (i : Fin m) : (vector w)[i.val] < q := by
  simpa [vector] using (w i).val_lt

theorem mark_quick {M : ℕ} (hm : m ≤ Nat.log 2 M) (j : Word m q × ZMod q)
    (hc : Base rank B (h j.1)) : Quick rank B M (mark rank h j) := by
  obtain ⟨k,hk,he⟩ := hc
  refine ⟨.marked k j.2.val m (vector j.1),⟨hk,j.2.val_lt,hm,fit _⟩,
    fun x => ⟨?_,program_length _ _ _ _⟩⟩
  unfold mark
  simp only [Code.run,ZMod.natCast_mod]
  split
  · simp [vector]
  · simp [he]
end Separate
end PolynomialVFT
