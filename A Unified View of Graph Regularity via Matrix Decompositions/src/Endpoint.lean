import Budget
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Padding
variable {V : Type} [Fintype V] (G : Graph V)

-- The undirected weight counts each off-diagonal pair and each loop once.
def W := (total G.adj + ∑ v, G.adj (v,v)) / 2

theorem total_le : total G.adj ≤ 2 * W G := by
  unfold W
  linarith only [show 0 ≤ ∑ v, G.adj (v,v) from sum_nonneg fun v _ => G.adj_nonneg _]

theorem W_loopless (hz : ∀ v, G.adj (v,v) = 0) : W G = total G.adj / 2 := by
  simp [W,hz]

-- Definition 6 at infinity, v5 lines 1896–1911. S and T may overlap.
def Display (η C : ℝ) : Prop :=
  ∀ S T, η * mass G.node ≤ vol G.node S → η * mass G.node ≤ vol G.node T →
    e G.adj S T / (vol G.node S * vol G.node T) ≤ C * W G / mass G.node ^ 2

def Pad (η : ℝ) : Prop :=
  ∃ P, η * mass G.node ≤ vol G.node P ∧ vol G.node P ≤ 2 * η * mass G.node

variable {G} {η C : ℝ}

theorem pad_of_small_nodes (hu : η ≤ 1) (hd : ∀ v, G.node v ≤ η * mass G.node) :
    Pad G η := by
  have hm := mass_nn G.positive
  let F := univ.filter fun S => η * mass G.node ≤ vol G.node S
  have hf : (univ : Finset V) ∈ F := mem_filter.mpr
    ⟨mem_univ _,mul_le_of_le_one_left hm hu⟩
  obtain ⟨P,hp,hmin⟩ := F.exists_min_image Finset.card ⟨_,hf⟩
  refine ⟨P,(mem_filter.mp hp).2,?_⟩
  rcases P.eq_empty_or_nonempty with he|⟨v,hv⟩
  · subst P
    have hem : IsEmpty V := by
      by_contra hn
      obtain ⟨v⟩ := not_isEmpty_iff.mp hn
      have ht := (G.positive v).trans_le (hd v)
      have hh := (mem_filter.mp hp).2
      simp [vol] at hh
      exact ht.not_ge hh
    simp [vol,mass]
  have hl : vol G.node (P.erase v) < η * mass G.node := by
    by_contra! hz
    exact (card_erase_lt_of_mem hv).not_ge (hmin _ (mem_filter.mpr ⟨mem_univ _,hz⟩))
  have hv' : vol G.node (P.erase v) + G.node v = vol G.node P := sum_erase_add _ _ hv
  linarith only [hv',hl,hd v]

theorem normalized [Nonempty V] (h : Display G η C) (hp : Pad G η)
    (he : 0 < η) (hc : 0 ≤ C) (hw : 0 < W G) :
    Data (fun z => G.adj z / W G) (fun v => G.node v / mass G.node) η C := by
  have hm : 0 < mass G.node := sum_pos (fun v _ => G.positive v) univ_nonempty
  refine ⟨fun v => div_pos (G.positive v) hm,?_,
    fun z => div_nonneg (G.adj_nonneg z) hw.le,fun z => by rw [G.adj_symm],?_,he,hc,?_,?_⟩
  · simp only [mass,← sum_div]
    exact div_self hm.ne'
  · rw [total,← sum_div]
    exact (div_le_iff₀ hw).mpr (total_le G)
  · obtain ⟨P,h1,h2⟩ := hp
    refine ⟨P,?_⟩
    rw [vol,← sum_div,le_div_iff₀ hm,div_le_iff₀ hm]
    exact ⟨h1,h2⟩
  intro S T hs ht
  simp only [vol,← sum_div,le_div_iff₀ hm] at hs ht
  have hs' := (mul_pos he hm).trans_le hs
  have ht' := (mul_pos he hm).trans_le ht
  have ha := (div_le_div_iff₀ (mul_pos hs' ht') (sq_pos_of_pos hm)).mp (h S T hs ht)
  unfold vol e at ha
  simp only [vol,e,← sum_div]
  field_simp
  linarith only [ha]

-- One common positive diagonal for all prefixes allowed by the logarithmic cap.
theorem repaired (h : Display G η C) (hp : Pad G η) (he : 0 < η) (hc : 0 ≤ C) :
    ∃ d : V → ℝ, ∀ r : ℕ, (4:ℝ)^r * η ≤ 1 → Pseudo G.adj d r (factor C * W G) := by
  have ht : 0 ≤ total G.adj := sum_nonneg fun z _ => G.adj_nonneg z
  have hw : 0 ≤ W G := by linarith only [ht,total_le G]
  rcases hw.eq_or_lt with hz|hw
  · refine ⟨fun _ => 1,fun r _ => ?_⟩
    rw [← hz,mul_zero]
    exact zero_pseudo G.adj G.adj_nonneg (by linarith only [ht,total_le G,hz]) r
  have hv : Nonempty V := by
    by_contra hem
    have : IsEmpty V := not_nonempty_iff.mp hem
    simp [W,total] at hw
  obtain ⟨d,_,_,hd⟩ := uniform (normalized h hp he hc hw) G.adj hw
    (fun z => (mul_div_cancel₀ _ hw.ne').symm)
  exact ⟨d,hd⟩

theorem logarithmic (he : 0 < η) (hu : η ≤ 1) (h : Display G η C)
    (hp : Pad G η) (hc : 0 ≤ C) :
    ∃ d : V → ℝ, ∀ r : ℕ, (r:ℝ) ≤ Real.log η⁻¹ / Real.log 4 →
      Pseudo G.adj d r (factor C * W G) := by
  obtain ⟨d,hd⟩ := repaired h hp he hc
  refine ⟨d,fun r hr => hd r ?_⟩
  have hi := (one_le_inv₀ he).mpr hu
  rw [← le_div_iff₀ he,one_div,← Real.log_le_log_iff (by positivity) (by linarith), Real.log_pow]
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 4))).mp hr

end GraphRegularity.Padding
