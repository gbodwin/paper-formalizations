import DirectedFlowCutGap.ShortPriceObstruction

/-! Price all forbidden coordinates at the cost of the cheapest allowed
solution. A finite minimum handles equality at the budget boundary. -/
namespace DirectedFlowCutGap.ForbiddenPriceMass
open scoped BigOperators
variable {E : Type} [Fintype E] [DecidableEq E]

def Round (P : Finset E → Prop) (u : E → ℝ) (f : ℝ) : Prop :=
  ∀ c : E → ℝ, (∀ e, 0 ≤ c e) → ∃ X, P X ∧ (∑ e ∈ X, c e) ≤ f * mwPotential u c

def fine (B : Finset E) (m : ℝ) (e : E) := if e ∈ B then m else 0

theorem cost (B : Finset E) (m : ℝ) (u : E → ℝ) :
    mwPotential u (fine B m) = m * ∑ e ∈ B, u e := by
  simp only [mwPotential,fine,ite_mul,zero_mul,← Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.mul_sum]

omit [Fintype E] in
theorem hit {B X : Finset E} {m : ℝ} (positive : 0 ≤ m) (e : E) (hx : e ∈ X) (hb : e ∈ B) :
    m ≤ ∑ i ∈ X, fine B m i := by
  have le := Finset.single_le_sum (f := fine B m) (fun i _ => by unfold fine; split <;> simp [positive]) hx
  simpa only [fine,hb,ite_true] using le

theorem legal {P : Finset E → Prop} {u : E → ℝ} {f : ℝ}
    (oracle : Round P u f) (B : Finset E) (small : f * (∑ e ∈ B, u e) < 1) :
    ∃ X, P X ∧ Disjoint X B := by
  obtain ⟨X,hx,fee⟩ := oracle (fine B 1) (fun e => by unfold fine; split <;> norm_num)
  rw [cost,one_mul] at fee
  exact ⟨X,hx,Finset.disjoint_left.mpr fun e he hb => small.not_ge
    ((hit zero_le_one e he hb).trans fee)⟩

theorem penalize {P : Finset E → Prop} {u : E → ℝ} {f a : ℝ}
    (oracle : Round P u f) (B : Finset E) (small : f * (∑ e ∈ B, u e) < 1)
    (fits : f * (1 + a * ∑ e ∈ B, u e) ≤ a) (hu : ∀ e, 0 ≤ u e)
    (c : E → ℝ) (hc : ∀ e, 0 ≤ c e) :
    ∃ X, (P X ∧ Disjoint X B) ∧ (∑ e ∈ X, c e) ≤ a * mwPotential u c := by
  classical
  let S := Finset.univ.filter fun X => P X ∧ Disjoint X B
  obtain ⟨X,hx⟩ := legal oracle B small
  have ne : S.Nonempty := ⟨X,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩
  obtain ⟨Y,hy,least⟩ := S.exists_min_image (fun X => ∑ e ∈ X,c e) ne
  let m := ∑ e ∈ Y, c e
  have hn : 0 ≤ m := Finset.sum_nonneg fun e _ => hc e
  have gratis (e : E) : 0 ≤ fine B m e := by unfold fine; split <;> simp [hn]
  obtain ⟨Z,hz,fee⟩ := oracle (fun e => c e + fine B m e) (fun e => add_nonneg (hc e) (gratis e))
  rw [Finset.sum_add_distrib] at fee
  have floor : m ≤ (∑ e ∈ Z, c e) + ∑ e ∈ Z, fine B m e := by
    by_cases good : Disjoint Z B
    · exact (least Z (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz,good⟩)).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun e _ => gratis e))
    · obtain ⟨e,he,hb⟩ := Finset.not_disjoint_iff.mp good
      exact (hit hn e he hb).trans (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => hc i))
  have eq : mwPotential u (fun e => c e + fine B m e) =
      mwPotential u c + m * ∑ e ∈ B, u e := by
    rw [← cost]
    simp only [mwPotential,add_mul,Finset.sum_add_distrib]
  rw [eq] at fee
  refine ⟨Y,(Finset.mem_filter.mp hy).2,?_⟩
  have pot : 0 ≤ mwPotential u c := Finset.sum_nonneg fun e _ => mul_nonneg (hc e) (hu e)
  have paid := mul_le_mul_of_nonneg_right fits pot
  change m ≤ _
  apply le_of_mul_le_mul_left _ (sub_pos.mpr small)
  linarith only [floor.trans fee,paid]

end DirectedFlowCutGap.ForbiddenPriceMass
