import GraphRegularity.Search
noncomputable section
open Finset
namespace GraphRegularity.Search
variable {n : ℕ} (e : Fin n × Fin n → Bool)

def penalty (p : Fin n × Fin n) : ℚ := if e p then 1 else -((n:ℚ)^2 + 1)
def ones (_ : Fin n) : ℚ := 1
def complete (C : Pair n) : Prop := ∀ p, inside C p → e p

theorem area (C : Pair n) :
    den ones C = ∑ p, if inside C p then (1:ℚ) else 0 := by
  rw [den,Fintype.sum_prod_type,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  cases h : C.1 i <;> cases g : C.2 j <;> simp [h,g,ones,inside]

theorem intact (C : Pair n) (h : complete e C) :
    ratio (num (penalty e)) ones C = Real.sqrt (den ones C) := by
  have he : num (penalty e) C = den ones C := by
    rw [area,num]
    apply sum_congr rfl
    intro p _
    by_cases hp : inside C p
    · simp [hp,penalty,h p hp]
    · simp [hp]
  rw [ratio,he,Real.div_sqrt]

theorem broken (C : Pair n) (h : ¬complete e C) : num (penalty e) C ≤ -1 := by
  unfold complete at h
  push Not at h
  obtain ⟨p,hp,hn⟩ := h
  let deficit (q : Fin n × Fin n) : ℚ := 1 - if inside C q then penalty e q else 0
  have hnn (q) : 0 ≤ deficit q := by
    unfold deficit penalty
    split
    · split <;> nlinarith [sq_nonneg (n:ℚ)]
    · norm_num
  have hb := single_le_sum (f := deficit) (fun q _ => hnn q) (mem_univ p)
  have hv : deficit p = 1 - -((n:ℚ)^2 + 1) := by simp [deficit,hp,penalty,hn]
  rw [hv] at hb
  unfold deficit at hb
  rw [sum_sub_distrib] at hb
  have hh : ∑ _ : Fin n × Fin n, (1:ℚ) = (n:ℚ)^2 := by simp [Fintype.card_prod,sq]
  rw [hh] at hb
  unfold num
  linarith

-- Every maximizer in Theorem 19 gives a maximum-edge biclique, for the signed score.
theorem biclique_reduction (seed : Pair n) (hs : complete e seed) (hp : 0 < den ones seed)
    (C : Pair n) (hc : 0 < den ones C)
    (hmax : ∀ D, 0 < den ones D →
      ratio (num (penalty e)) ones D ≤ ratio (num (penalty e)) ones C) :
    complete e C ∧ ∀ D, complete e D → den ones D ≤ den ones C := by
  have hc' : 0 < (den ones C : ℝ) := by exact_mod_cast hc
  have ok : complete e C := by
    by_contra hn
    have hpos := hmax seed hp
    rw [intact e seed hs,ratio] at hpos
    have hh := (div_pos_iff_of_pos_right (Real.sqrt_pos.mpr hc')).mp
      (lt_of_lt_of_le (Real.sqrt_pos.mpr (by exact_mod_cast hp)) hpos)
    have ht : 0 < num (penalty e) C := by exact_mod_cast hh
    linarith [broken e C hn]
  refine ⟨ok,fun D hD => ?_⟩
  rcases le_or_gt (den ones D) 0 with hd|hd
  · exact hd.trans hc.le
  have ht := hmax D hd
  rw [intact e C ok,intact e D hD,Real.sqrt_le_sqrt_iff hc'.le] at ht
  exact_mod_cast ht

end GraphRegularity.Search
