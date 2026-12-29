import Endpoint
import GraphRegularity.Infinity
noncomputable section
open Finset
open scoped Classical
namespace GraphRegularity.Padding

variable {V : Type} [Fintype V] [Nonempty V]

-- If all qualifying sets have at least half the volume, the display follows
-- from nonnegativity alone. Small η then excludes any padding set.
theorem vacuity (G : Graph V) {η : ℝ} (he : 0 < η) (ht : η ≤ 1/8)
    (h : ∀ S, η * mass G.node ≤ vol G.node S → mass G.node ≤ 2 * vol G.node S) :
    Display G η 8 ∧ ¬Pad G η := by
  have hm : 0 < mass G.node := sum_pos (fun v _ => G.positive v) univ_nonempty
  constructor
  · intro S T hs ht'
    have hs' := (mul_pos he hm).trans_le hs
    have ht'' := (mul_pos he hm).trans_le ht'
    have hu : e G.adj S T ≤ total G.adj := sum_le_univ_sum_of_nonneg G.adj_nonneg
    have hv := mul_le_mul (h S hs) (h T ht') hm.le (hm.le.trans (h S hs))
    have hw : 0 ≤ W G := by
      have hn : 0 ≤ total G.adj := sum_nonneg fun p _ => G.adj_nonneg p
      linarith only [total_le G,hn]
    apply (div_le_div_iff₀ (mul_pos hs' ht'') (sq_pos_of_pos hm)).mpr
    apply (mul_le_mul_of_nonneg_right (hu.trans (total_le G)) (sq_nonneg _)).trans
    linarith only [mul_le_mul_of_nonneg_left hv hw]
  · rintro ⟨P,h1,h2⟩
    linarith only [h P h1,h2,mul_le_mul_of_nonneg_right ht hm.le,hm]

def partner {n : ℕ} (i : Fin n × Bool) := (i.1,!i.2)

theorem matching {n : ℕ} (hn : 0 < n) (K : ℝ) (hk : (4*K)^2 < (n:ℝ))
    {η : ℝ} (he : 0 < η) (ht : η ≤ 1/8) :
    ∃ G : Graph (Fin n × Bool), G.adj = Matching.edges partner ∧
      (∀ v, G.edge (v,v) = 0) ∧ 0 < W G ∧ Display G η 8 ∧ ¬Pad G η ∧
      ∀ r ≥ (2*n)^2, ∀ d, ¬Pseudo G.adj d r (K * W G) := by
  let V := Fin n × Bool
  have hv : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let x : V := (⟨0,hn⟩,false)
  let A := Matching.edges (partner (n:=n))
  have hi : Function.Involutive (partner (n:=n)) := by intro p; simp [partner]
  have ha (p) : 0 ≤ A p := by unfold A Matching.edges; split <;> positivity
  obtain ⟨hd,hl⟩ := Infinity.concentrate x η he
  obtain ⟨G,hg,hadj⟩ := Infinity.change_weights A ha (Matching.symmetric _ hi) _ hd
  have hz (v) : G.adj (v,v) = 0 := by
    rw [hadj]
    rcases v with ⟨i,b⟩
    cases b <;> simp [A,Matching.edges,partner]
  have hw : W G = total A / 2 := by rw [W_loopless G hz,hadj]
  have hmass : 0 < W G := by
    rw [hw,Matching.total_edges]
    have hp : 0 < (Fintype.card V:ℝ) := by exact_mod_cast Fintype.card_pos
    exact half_pos (sq_pos_of_pos hp)
  obtain ⟨hdisplay,hpad⟩ := vacuity G he ht (by rw [hg]; exact hl)
  refine ⟨G,hadj,fun v => ?_,hmass,hdisplay,hpad,?_⟩
  · exact (mul_eq_zero.mp (show G.node v * G.node v * G.edge (v,v) = 0 from hz v)).resolve_left
      (mul_pos (G.positive _) (G.positive _)).ne'
  intro r hr d hp
  rw [hadj,hw,show K * (total A / 2) = K/2 * total A by ring] at hp
  have hc : Fintype.card (Fin n × Bool) = 2*n := by
    rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,mul_comm]
  have hu := Matching.forced _ hi (pseudo_mono A hp (by rw [hc]; exact hr))
  have hb := pow_le_pow_left₀ (Real.sqrt_nonneg _) hu 2
  rw [Real.sq_sqrt (by positivity),hc] at hb
  push_cast at hb
  nlinarith

-- Uniform failure at every proposed positive lower constant in Θ(log(1/η)).
theorem refute (K c ζ : ℝ) (hc : 0 < c) (hz : 0 < ζ) (N : ℕ) :
    ∃ n : ℕ, N < n ∧ ∃ δ : ℝ, 0 < δ ∧ δ < ζ ∧
    ∀ η : ℝ, 0 < η → η ≤ δ →
    ∃ G : Graph (Fin n × Bool), G.adj = Matching.edges partner ∧
      (∀ v, G.edge (v,v) = 0) ∧ 0 < W G ∧ Display G η 8 ∧ ¬Pad G η ∧
      ∀ r : ℕ, c * Real.log η⁻¹ ≤ r → ∀ d, ¬Pseudo G.adj d r (K * W G) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max ((4*K)^2) (N:ℝ))
  obtain ⟨hk,hn'⟩ := max_lt_iff.mp hn
  have hN : N < n := by exact_mod_cast hn'
  let t := (((2*n)^2 : ℕ) : ℝ) / c
  let δ := min (ζ/2) (min (1/8) (Real.exp (-t)))
  have hd : 0 < δ := by unfold δ; positivity
  have hδ : δ < ζ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  refine ⟨n,hN,δ,hd,hδ,?_⟩
  intro η he hη
  obtain ⟨ht,hlog⟩ := le_min_iff.mp (le_min_iff.mp hη).2
  obtain ⟨G,ha,h0,hw,hg,hp,hbad⟩ := matching (Nat.zero_lt_of_lt hN) K hk he ht
  refine ⟨G,ha,h0,hw,hg,hp,fun r hr => hbad r ?_⟩
  have hh := Real.log_le_log he hlog
  rw [Real.log_exp] at hh
  have hu : t ≤ Real.log η⁻¹ := by rw [Real.log_inv]; linarith
  have hv := (div_le_iff₀ hc).mp hu
  rw [mul_comm (Real.log η⁻¹) c] at hv
  exact_mod_cast hv.trans hr

end GraphRegularity.Padding
