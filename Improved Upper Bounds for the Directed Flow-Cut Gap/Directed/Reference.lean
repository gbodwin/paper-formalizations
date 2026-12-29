import Directed.Rational

namespace Directed.Rational
open Finset
variable {E : Type} [Fintype E] [DecidableEq E]
    (R : Finset (Finset E)) (c : E → ℚ)

def embed (T : ↥(essential R)) : ↥R := ⟨T.val,(mem_filter.mp T.property).1⟩

def extend (f : ↥(essential R) → ℚ) (S : ↥R) := ∑ T, if embed R T = S then f T else 0

theorem integral (f : ↥(essential R) → ℚ) (g : ↥R → ℚ) :
    ∑ S, extend R f S * g S = ∑ T, f T * g (embed R T) := by
  simp only [extend,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

theorem expand {f : ↥(essential R) → ℚ} {w : E → ℚ}
    (h : Optimal c w f) : Optimal c w (extend R f) := by
  obtain ⟨⟨hf,hl⟩,hw,hcov,he⟩ := h
  refine ⟨⟨?_,?_⟩,hw,(cover_essential R hw).mp hcov,?_⟩
  · intro S
    apply sum_nonneg
    intro T _
    split
    · exact hf _
    · exact le_rfl
  · intro x
    have e := integral R f (fun S => if x ∈ S.val then 1 else 0)
    simp only [mul_ite,mul_one,mul_zero,embed] at e
    refine e.trans_le (le_trans (le_of_eq ?_) (hl x))
    apply sum_congr rfl
    intro T _
    split <;> simp_all only [↓reduceIte,mul_zero,mul_one]
  · simpa using (integral R f (fun _ => 1)).trans (by simpa using he :
      ∑ T, f T * (1:ℚ) = bill c w)

/-- A total reference solver. The two components return a set of optimal
packing/covering pairs and all optimal integral cuts respectively. -/
def run (hc : ∀ i, 0 ≤ c i) :=
  ((optimize (essential R) c hc).image (fun p => (extend R p.1,p.2)), winners R c)

theorem run_spec (hc : ∀ i, 0 ≤ c i) :
    ((run R c hc).1.Nonempty ↔ ∅ ∉ R) ∧ ((run R c hc).2.Nonempty ↔ ∅ ∉ R) ∧
    (∀ p ∈ (run R c hc).1, Optimal c p.2 p.1) ∧
    (∀ X ∈ (run R c hc).2, Hits R X ∧ ∀ Y, Hits R Y → ∑ x ∈ X, c x ≤ ∑ x ∈ Y, c x) := by
  refine ⟨?_,winners_iff,?_,fun _ hx => mem_winners.mp hx⟩
  · simp only [run,image_nonempty,total]
    have eq : ∅ ∈ essential R ↔ ∅ ∈ R := by
      constructor
      · exact fun h => (mem_filter.mp h).1
      · exact fun h => mem_filter.mpr ⟨h,fun _ _ h' => (subset_empty.mp h').symm⟩
    rw [eq]
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact expand R c (sound _ _ _ hq)

end Directed.Rational
