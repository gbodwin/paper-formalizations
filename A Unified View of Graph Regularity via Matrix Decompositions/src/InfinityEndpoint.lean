import Failure
noncomputable section
open Finset
open scoped Classical
namespace GraphRegularity.Padding
variable {V : Type} [Fintype V] (G : Graph V)

-- For overlapping tests, count each edge once even when both orientations
-- lie in S × T. A loop has only one representative.
def once (S T : Finset V) :=
  ∑ z ∈ S ×ˢ T, if z.1 ≠ z.2 ∧ z.swap ∈ S ×ˢ T then G.adj z / 2 else G.adj z

def DisplayOnce (η C : ℝ) : Prop :=
  ∀ S T, η * mass G.node ≤ vol G.node S → η * mass G.node ≤ vol G.node T →
    once G S T / (vol G.node S * vol G.node T) ≤ C * W G / mass G.node ^ 2

omit [Fintype V] in
theorem bracket (S T : Finset V) :
    once G S T ≤ e G.adj S T ∧ e G.adj S T ≤ 2 * once G S T := by
  rw [once,e,mul_sum]
  constructor <;> apply sum_le_sum <;> intro z _ <;> split <;> linarith only [G.adj_nonneg z]

variable {G} {η C : ℝ}

theorem conventions :
    (Display G η C → DisplayOnce G η C) ∧ (DisplayOnce G η C → Display G η (2*C)) := by
  have hn (S : Finset V) : 0 ≤ vol G.node S := sum_nonneg fun i _ => (G.positive i).le
  constructor
  · intro h S T hs ht
    exact (div_le_div_of_nonneg_right (bracket G S T).1 (mul_nonneg (hn S) (hn T))).trans
      (h S T hs ht)
  intro h S T hs ht
  apply (div_le_div_of_nonneg_right (bracket G S T).2 (mul_nonneg (hn S) (hn T))).trans
  rw [mul_div_assoc 2, mul_assoc 2 C, mul_div_assoc 2 (C * W G)]
  exact mul_le_mul_of_nonneg_left (h S T hs ht) (by norm_num)

theorem repaired_once (h : DisplayOnce G η C) (hp : Pad G η)
    (he : 0 < η) (hc : 0 ≤ C) :
    ∃ d : V → ℝ, ∀ r : ℕ, (4:ℝ)^r * η ≤ 1 → Pseudo G.adj d r (factor (2*C) * W G) :=
  repaired (conventions.2 h) hp he (by positivity)

theorem both_fail (K c ζ : ℝ) (hc : 0 < c) (hz : 0 < ζ) (N : ℕ) :
    ∃ n : ℕ, N < n ∧ ∃ δ : ℝ, 0 < δ ∧ δ < ζ ∧
    ∀ η : ℝ, 0 < η → η ≤ δ →
    ∃ G : Graph (Fin n × Bool), G.adj = Matching.edges partner ∧
      (∀ v, G.edge (v,v) = 0) ∧ 0 < W G ∧ Display G η 8 ∧ DisplayOnce G η 8 ∧ ¬Pad G η ∧
      ∀ r : ℕ, c * Real.log η⁻¹ ≤ r → ∀ d, ¬Pseudo G.adj d r (K * W G) := by
  obtain ⟨n,hn,δ,hd,hd',hu⟩ := refute K c ζ hc hz N
  refine ⟨n,hn,δ,hd,hd',fun η he ht => ?_⟩
  obtain ⟨G,ha,h0,hw,hg,hp,hbad⟩ := hu η he ht
  exact ⟨G,ha,h0,hw,hg,conventions.1 hg,hp,hbad⟩

end GraphRegularity.Padding
