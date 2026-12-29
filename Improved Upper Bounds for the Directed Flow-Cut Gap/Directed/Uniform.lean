import Directed.Series
import Directed.Unit

namespace Directed
open Finset
variable {V K : Type} [Fintype V] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {G : V → V → Prop} {m : V → ℕ} {w : V → K} {A W k : K}

theorem far_series (hm : ∀ x, 0 < m x) (hk : 0 ≤ k) (hw : ∀ x, w x ≤ m x * k)
    {a b : V} (hf : Far G w a b) :
    Far (series G m) (fun _ => k) (stop hm a) (start hm b) := by
  classical
  intro T h
  let U := univ.filter (fun x => ∀ i : Fin (m x), (⟨x,i⟩ : Copies m) ∈ T)
  have hc : Can G U a b := project_series
    (fun x hx => mem_filter.mpr ⟨mem_univ x,hx⟩) h (stop_val hm a) rfl
  have sub : fibre m U ⊆ T := by
    intro y hy
    exact (mem_filter.mp (mem_sigma.mp hy).1).2 y.2
  calc
    1 ≤ ∑ x ∈ U, w x := hf _ hc
    _ ≤ ∑ x ∈ U, (m x : K) * k := sum_le_sum fun x _ => hw x
    _ = ∑ _ ∈ fibre m U, k := by
      unfold fibre
      rw [sum_sigma]
      simp [nsmul_eq_mul]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => hk)

theorem pull_series (hm : ∀ x, 0 < m x) (hk : 0 ≤ k) (hw : ∀ x, w x ≤ m x * k)
    {Y : Finset (Copies m)} (hy : Cuts (series G m) (fun _ => k) Y) :
    ∃ X : Finset V, Cuts G w X ∧ X.card ≤ Y.card := by
  classical
  refine ⟨Y.image Sigma.fst, ?_, card_image_le⟩
  intro a b hf S hs
  have hne : a ≠ b := by
    rintro rfl
    exact one_pos.not_ge (by simpa only [sum_empty] using hf ∅ (.refl a) : (1 : K) ≤ 0)
  obtain ⟨y,hy',hmem⟩ := hy _ _ (far_series hm hk hw hf) _ (lift_series hm hs hne)
  exact ⟨y.1,(mem_sigma.mp hy').1,mem_image_of_mem Sigma.fst hmem⟩

/-- Uniform-weight subproblem. The reciprocal length is in the Lemma 9 range. -/
def UniformBound (n : ℕ) (W A : K) : Prop :=
  ∀ (U : Type) [Fintype U] (H : U → U → Prop) (k : K), Fintype.card U ≤ n →
    0 < k → k ≤ 1 → 1 ≤ (Fintype.card U : K) * k → (Fintype.card U : K) * k ≤ W →
    ∃ Y : Finset U, Cuts H (fun _ => k) Y ∧ (Y.card : K) ≤ (Fintype.card U : K) * k * A

variable [FloorSemiring K]

/-- Finite form of Theorem 28 with a guaranteed nonempty chain for weight zero. -/
theorem reduce_uniform {n : ℕ} (ha : 1 ≤ A) (solve : UniformBound (2*n) (2*W) A) :
    UnitBound n W (2*A) := by
  intro U i H u hn hu hW
  have ha0 : 0 ≤ A := zero_le_one.trans ha
  have hpos : 0 ≤ ∑ x, u x := sum_nonneg fun x _ => hu x
  by_cases h : ∑ x, u x < 1
  · exact ⟨∅, small_total hu h H, by simp only [card_empty,Nat.cast_zero]; positivity⟩
  have h1 := le_of_not_gt h
  have htot : 0 < ∑ x, u x := zero_lt_one.trans_le h1
  by_cases hb : (Fintype.card U : K) ≤ ∑ x, u x
  · refine ⟨univ, ?_, ?_⟩
    · intro a b hf S hs
      have he : S ≠ ∅ := by
        rintro rfl
        exact one_pos.not_ge (by simpa only [sum_empty] using hf ∅ hs : (1 : K) ≤ 0)
      obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr he
      exact ⟨x,hx,mem_univ _⟩
    · rw [card_univ]
      exact hb.trans (le_mul_of_one_le_right hpos (by linarith))
  have hlt := lt_of_not_ge hb
  let N : K := Fintype.card U
  have hN : 0 < N := htot.trans hlt
  let k : K := (∑ x, u x) / N
  have hk : 0 < k := div_pos htot hN
  have hu1 : k ≤ 1 := (div_le_one hN).mpr hlt.le
  have e : N * k = ∑ x, u x := mul_div_cancel₀ _ hN.ne'
  let m : U → ℕ := fun x => ⌊u x / k⌋₊ + 1
  have hm : ∀ x, 0 < m x := fun _ => Nat.succ_pos _
  have lo : ∀ x, u x ≤ (m x : K) * k := by
    intro x
    rw [← div_le_iff₀ hk]
    simpa only [m,Nat.cast_add,Nat.cast_one] using (Nat.lt_floor_add_one (u x / k)).le
  have hi : ∀ x, (m x : K) * k ≤ u x + k := by
    intro x
    simp only [m,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact add_le_add_left ((le_div_iff₀ hk).mp (Nat.floor_le (div_nonneg (hu x) hk.le))) _
  let M : K := Fintype.card (Copies m)
  have hs : M * k = ∑ x, (m x : K) * k := by
    unfold M
    rw [copies_size,Nat.cast_sum,sum_mul]
  have hlo : 1 ≤ M*k := h1.trans ((sum_le_sum fun x _ => lo x).trans_eq hs.symm)
  have hhi : M*k ≤ 2 * ∑ x, u x := by
    rw [hs]
    refine (sum_le_sum (fun x _ => hi x)).trans ?_
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,show (Fintype.card U : K)*k = _ from e]
    exact le_of_eq (by ring)
  have hsize : Fintype.card (Copies m) ≤ 2*n := by
    apply (Nat.cast_le (α := K)).mp
    push_cast
    apply le_of_mul_le_mul_right _ hk
    rw [mul_assoc]
    exact hhi.trans (mul_le_mul_of_nonneg_left
      (e.symm.trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hk.le)) (by norm_num))
  obtain ⟨Y,hy,hy'⟩ := solve (Copies m) (series H m) k hsize hk hu1 hlo
    (hhi.trans (mul_le_mul_of_nonneg_left hW (by norm_num)))
  obtain ⟨X,hx,hx'⟩ := pull_series hm hk.le lo hy
  refine ⟨X,hx,(Nat.cast_le.mpr hx').trans (hy'.trans ?_)⟩
  exact (mul_le_mul_of_nonneg_right hhi ha0).trans_eq (by ring)
end Directed
