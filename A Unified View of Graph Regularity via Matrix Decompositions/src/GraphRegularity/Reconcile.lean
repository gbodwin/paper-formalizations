import GraphRegularity.LooplessScale
noncomputable section
open scoped Classical
namespace GraphRegularity
variable {V : Type} [Fintype V]

-- The signed expansion and the graph partition use the very same prefix.
-- Only the graph output requires the extra averaging operation.
theorem signed_and_partition (G : Graph V) {d : V → ℝ} {r : ℕ} {B : ℝ}
    (hr : 0 < r) (h : Pseudo G.adj d r B) :
    ∃ i < r, ∃ (M : Mat V) (f : V → Label i) (Y : Graph V),
      Positive.SignedExpansion M (Fin i) ∧
      (∀ C, |rect (G.adj - full d M) C| * Real.sqrt r ≤ B) ∧
      Positive.SignedExpansion (Positive.sym M) (Bool × Fin i) ∧
      (∀ p, Positive.sym M p.swap = Positive.sym M p) ∧
      (∀ C, |rect (G.adj - full d (Positive.sym M)) C| * Real.sqrt r ≤ B) ∧
      (∀ p q : V × V, f p.1 = f q.1 → f p.2 = f q.2 → M p = M q) ∧
      Fintype.card (Label i) = 4^i ∧ Y.node = d ∧ ConstantOn f Y ∧
      ∀ C, |rect (G.adj - Y.adj) C| * Real.sqrt r ≤ 2 * B := by
  obtain ⟨i,hi,f,hf,he⟩ := theorem11 G.adj hr h
  let M := output G.adj d i
  have hm : Positive.SignedExpansion M (Fin i) := cuts G.adj h.1 i
  refine ⟨i,hi,M,f,G.coarse f h.1,hm,he,Positive.signed_sym M hm,
    fun p => by simp [Positive.sym,add_comm],?_,hf,label_card i,rfl,
    coarse_constant G f h.1,fun C => ?_⟩
  · intro C
    have hs : 0 < Real.sqrt r := by positivity
    exact (le_div_iff₀ hs).mp <| Positive.sym_error G d M
      (fun D => (le_div_iff₀ hs).mpr (he D)) C
  let E := G.adj - full d (output G.adj d i)
  change |rect (G.adj - full d (averaged G.adj d f)) C| * _ ≤ _
  rw [average_identity G.adj f h.1 hf,rect_sub,transfer E f h.1 C]
  obtain ⟨D,hD⟩ := round_two E (fun v => frac d f C.1 (f v)) (fun v => frac d f C.2 (f v))
    (fun v => frac_bounds f h.1 C.1 _) (fun v => frac_bounds f h.1 C.2 _)
  apply (mul_le_mul_of_nonneg_right (abs_sub _ _) (Real.sqrt_nonneg _)).trans
  rw [add_mul,two_mul]
  exact add_le_add (he C) ((mul_le_mul_of_nonneg_right hD (Real.sqrt_nonneg _)).trans (he D))

end GraphRegularity
