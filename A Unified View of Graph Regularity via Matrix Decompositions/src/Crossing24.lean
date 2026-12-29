import Pieces24
noncomputable section
open scoped Classical
open Finset
namespace Wrap
variable {I V : Type} [Fintype I] [Fintype V] {k : ℕ}

theorem colored_source (A : I → Box V V) {c : Finset I → Fin k}
    (hc : Proper (signatures A) c) {d : V → ℝ} (hd : ∀ x, 0 < d x)
    {B : ℝ} (hb : 0 ≤ B) (he : (∑ x, d x)^2 * energy d d (value A) ≤ B^2) :
    ∃ (J : Type) (_ : Fintype J) (F : J → Box V V),
      Fintype.card J ≤ 2*k*Fintype.card I*2^k ∧ value F = value A ∧
      (∀ p, (active F p).card ≤ 1) ∧ (∑ j, vol d d (F j)) ≤ B ∧
      ∀ j, |(F j).c| * (∑ x, if (F j).row x then d x else 0) *
        (∑ y, if (F j).col y then d y else 0) ≤ B := by
  obtain ⟨J,inst,F,hj,hv,hs,ha⟩ := colored A hc
  have ht := (ha d d).trans_le (weighted_total d hd (value A) hb he)
  refine ⟨J,inst,F,hj,hv,hs,ht,?_⟩
  intro j
  rw [← factored]
  exact le_trans (single_le_sum (f := fun i => vol d d (F i))
    (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (hd _).le (hd _).le) (abs_nonneg _)) (mem_univ j)) ht

omit [Fintype V] in
theorem unique_val (A : I → Box V V) (h : ∀ p, (active A p).card ≤ 1)
    {i : I} {p : V × V} (hp : (A i).hit p) : value A p = (A i).c := by
  rw [value,sum_eq_single i]
  · rw [Box.atP,ite_eq_left hp]
  · intro j _ hn
    have he : ¬(A j).hit p := fun e => hn (card_le_one.mp (h p) j
      (mem_filter.mpr ⟨mem_univ _,e⟩) i (mem_filter.mpr ⟨mem_univ _,hp⟩))
    rw [Box.atP,ite_eq_right he]
  · simp

variable {T : Type} [Fintype T]
def Separate (X : V × V → ℝ) (x y : T → V) :=
  (∀ i, X (x i,y i) ≠ 0) ∧ ∀ i j, X (x i,y j) = X (x i,y i) → i = j

omit [Fintype V] in
theorem force_count (A : I → Box V V) (h : ∀ p, (active A p).card ≤ 1)
    {x y : T → V} (ht : Separate (value A) x y) : Fintype.card T ≤ Fintype.card I := by
  have get (t : T) : ∃ i, (A i).hit (x t,y t) := by
    by_contra! hn
    exact ht.1 t (by simp [value,Box.atP,hn])
  choose f hf using get
  apply Fintype.card_le_of_injective f
  intro i j he
  have e := hf j
  rw [← he] at e
  exact ht.2 i j ((unique_val A h (i := f i) (p := (x i,y j))
    ⟨(hf i).1,e.2⟩).trans (unique_val A h (hf i)).symm)

theorem force_color {X : V × V → ℝ} {x y : T → V} (ht : Separate X x y)
    (A : I → Box V V) (ha : value A = X) {c : Finset I → Fin k}
    (hc : Proper (signatures A) c) :
    Fintype.card T ≤ 2*k*Fintype.card I*2^k := by
  obtain ⟨J,inst,F,hj,hv,hs,_⟩ := colored A hc
  rw [← ha,← hv] at ht
  exact (force_count F hs ht).trans hj

theorem force_edges {X : V × V → ℝ} {x y : T → V} (ht : Separate X x y)
    (A : I → Box V V) (ha : value A = X)
    (hk : 0 < k) (hl : 2*k*Fintype.card I*2^k < Fintype.card T) :
    k*(k+1) ≤ edges (signatures A) := by
  by_contra! h
  obtain ⟨_,hc⟩ := colorable _ hk h
  exact hl.not_ge (force_color ht A ha hc)
end Wrap
