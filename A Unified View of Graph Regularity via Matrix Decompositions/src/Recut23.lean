import Difference23
noncomputable section
open scoped Classical
open Finset Real
namespace Wrap
variable {I U V : Type} [Fintype I] [Fintype U] [Fintype V]

def quiet (A : I → Box U V) (p : U × V) := (active A p).card ≤ 2
def base (A : I → Box U V) (h : Laminar (crowds A)) (k : I × Bool) :=
  remove (A k.1) (Classical.choose (base_cut A h k.1)) k.2

theorem base_value (A : I → Box U V) (h : Laminar (crowds A)) (p : U × V) :
    value (base A h) p = if quiet A p then value A p else 0 := by
  rw [value,Fintype.sum_prod_type,value,ite_sum_zero]
  apply sum_congr rfl
  intro i _
  have he := remove_sum (A i) (Classical.choose (base_cut A h i)) p id rfl
  simp only [Classical.choose_spec (base_cut A h i) p] at he
  simp only [id_eq] at he
  change (∑ z, (remove (A i) (Classical.choose (base_cut A h i)) z).atP p) = _
  rw [he]
  by_cases e : (active A p).card ≤ 2 <;> simp [quiet,e,Box.atP]

theorem base_depth (A : I → Box U V) (h : Laminar (crowds A)) :
    depthTwo (base A h) := by
  intro p
  rw [active,card_filter,Fintype.sum_prod_type]
  calc
    _ = ∑ i, if (active A p).card ≤ 2 ∧ (A i).hit p then (1:ℕ) else 0 := by
      apply sum_congr rfl
      intro i _
      have e := remove_count (A i) (Classical.choose (base_cut A h i)) p
      simp only [Classical.choose_spec (base_cut A h i) p] at e
      exact e
    _ ≤ 2 := by
      by_cases e : (active A p).card ≤ 2
      · simp only [e,true_and,← card_filter]
        exact e
      · simp [e]

theorem base_coeff {u : U → ℝ} {v : V → ℝ} (hu : Prob u) (hv : Prob v)
    (A : I → Box U V) (h : Laminar (crowds A)) (k : I × Bool) :
    |(base A h k).c| * √(area u v (base A h k).hit) ≤
    |(A k.1).c| * √(area u v (A k.1).hit) := by
  have e : (base A h k).c = (A k.1).c := by
    unfold base remove
    split <;> rfl
  rw [e]
  exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt
    (subset_area hu hv (fun p => clipped _ _ _ p))) (abs_nonneg _)

def height (A : I → Box U V) (S : Finset I) := ∑ i ∈ S, (A i).c

def top (A : I → Box U V) (h : Laminar (crowds A))
    (k : ↥(crowds A) × Bool) :=
  remove (interBox A k.1.val (height A k.1.val)) (Classical.choose (crowd_cut A h k.1)) k.2

theorem top_value (A : I → Box U V) (h : Laminar (crowds A)) (p : U × V)
    (g : ℝ → ℝ) (hg : g 0 = 0) :
    ∑ k, g ((top A h k).atP p) = if quiet A p then 0 else g (value A p) := by
  have hv : value A p = height A (active A p) := by
    simp only [value,height,active,sum_filter,Box.atP]
  rw [Fintype.sum_prod_type,hv]
  calc
    _ = ∑ S : ↥(crowds A), if S.val = active A p then g (height A S.val) else 0 := by
      apply sum_congr rfl
      intro S _
      have e := remove_sum (interBox A S.val (height A S.val))
        (Classical.choose (crowd_cut A h S)) p g hg
      simp only [cover_iff,Classical.choose_spec (crowd_cut A h S) p] at e
      exact e
    _ = _ := by
      by_cases hp : quiet A p
      · rw [ite_eq_left hp]
        apply sum_eq_zero
        intro S _
        have hn : S.val ≠ active A p := by
          intro he
          have hc := ((is_crowd A _).mp S.property).2
          rw [he] at hc
          exact hc.not_ge hp
        exact ite_eq_right hn
      · let S : ↥(crowds A) :=
          ⟨active A p,(is_crowd A _).mpr ⟨⟨p,rfl⟩,lt_of_not_ge hp⟩⟩
        rw [ite_eq_right hp,sum_eq_single S]
        · simp [S]
        · intro T _ hne
          exact ite_eq_right fun e => hne (Subtype.ext e)
        · simp

theorem recut (A : I → Box U V) (h : Laminar (crowds A)) :
    value A = fun p => value (base A h) p + value (top A h) p := by
  funext p
  have e := top_value A h p id rfl
  simp only [id_eq] at e
  have htop : value (top A h) p = _ := e
  rw [base_value,htop]
  split <;> simp
end Wrap
