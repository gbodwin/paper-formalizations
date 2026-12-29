import Spanning.LevelBudget
import Spanning.LevelPaperSize

namespace Spanning.Levels
open Finset
variable {n k j : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [FloorSemiring K] {ρ : K} {I : Input n} {b : Bias K} {a : Tape n k}

theorem support (m : (paper b I k ρ j).mass a ≠ 0) (t : Fin (k+1)) (v : Vertex n) :
    a.2 t v ∈ draw (degreeRow I v) (amount I ρ j v) := by
  by_contra h
  apply m
  have z : (rowLaw I ρ j v).mass (a.2 t v) = 0 := by simp [rowLaw,Law.uniform,h]
  have y : (Law.independent (rowLaw I ρ j)).mass (a.2 t) = 0 :=
    prod_eq_zero (mem_univ v) z
  change _ * (∏ i, (Law.independent (rowLaw I ρ j)).mass (a.2 i)) = 0
  rw [prod_eq_zero (mem_univ t) y,mul_zero]

theorem actual_row (m : (paper b I k ρ j).mass a ≠ 0) (t : Fin (k+1)) (v : Vertex n) :
    let r := (plan I a).sample t.val v
    r.Nodup ∧ r.toFinset = a.2 t v ∧ r.length = min (amount I ρ j v) (I.degree v) := by
  intro r
  obtain ⟨sub,c⟩ := mem_powersetCard.mp (support m t v)
  have q : r.Nodup := by
    simp only [r,plan,readRows,dite_eq_left t.isLt]
    exact (I.unique v).filter _
  have e : r.toFinset = a.2 t v := by
    ext w
    rw [List.mem_toFinset,sample_at]
    exact ⟨fun h => h.2,fun h => ⟨List.mem_toFinset.mp (sub h),h⟩⟩
  rw [row_card] at c
  exact ⟨q,e,by rw [← List.toFinset_card_of_nodup q,e,c]⟩

def sampled (I : Input n) (a : Tape n k) :=
  ∑ t : Fin (k+1), ∑ v, ((plan I a).sample t.val v).length

theorem sampled_budget (m : (paper b I k ρ j).mass a ≠ 0) (hp : 1 ≤ ρ) :
    (sampled I a : K) ≤ ((k:K)+1)*(n+4*j*I.graph.card/ρ) := by
  have one (t : Fin (k+1)) : ∑ v, ((plan I a).sample t.val v).length = slots I ρ j :=
    sum_congr rfl fun v _ => (actual_row m t v).2.2
  simp only [sampled,one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  exact mul_le_mul_of_nonneg_left (slot_budget I hp j) (by positivity)

end Spanning.Levels
