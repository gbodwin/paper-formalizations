import RealRecords
import LightEFTSpanners.PreserverWeightPositivity
import LightEFTSpanners.CorrectedBitSourceRuntime

namespace LightEFTSpanners.Raw.Binary
open SimpleGraph LightSpanners FiniteProbability CorrectedRuntime
variable {n f q k s time : ℕ} {w : Key n → ℝ} {a t L : ℝ} {xs : List (Row n)}
variable {G H R Q : SimpleGraph (Fin n)} {A : Job n} {eps : ℚ}

theorem transfer_stretch (h : Encodes xs G w a) (ht : 0 ≤ t)
    (hp : IsEFTSpanner (graph xs) H (realWeight xs) t f) :
    IsEFTSpanner G H w (t*a) f := by
  rw [h.2.1] at hp
  refine ⟨hp.1,fun F hf => ⟨afterFaults_mono hp.1 F,?_⟩⟩
  intro x y p
  obtain ⟨r,hr⟩ := (hp.2 F hf).2 x y p
  refine ⟨r,?_⟩
  calc
    _ ≤ walkWeight (realWeight xs) r := by
      apply walkWeight_mono
      intro e he
      exact (h.2.2 e (edgeSet_mono hp.1 ((mem_afterFaults H F e).mp (r.edges_subset_edgeSet he)).1)).1
    _ ≤ _ := hr
    _ ≤ t*(a*walkWeight w p) := by
      apply mul_le_mul_of_nonneg_left _ ht
      rw [← walkWeight_scale]
      exact walkWeight_mono p fun e he => (h.2.2 e
        ((mem_afterFaults G F e).mp (p.edges_subset_edgeSet he)).1).2
    _ = _ := by ring

theorem transfer_light (h : Encodes xs G w a) (hw : ∀ e ∈ G.edgeSet, 0 < w e)
    (ha : 0 < a) (hL : 0 ≤ L) (hH : H ≤ graph xs)
    (hr : IsMinimumFTPreserver (graph xs) R (realWeight xs) q)
    (hq : IsMinimumFTPreserver G Q w q) (hl : competitiveLightness H R (realWeight xs) ≤ L) :
    competitiveLightness H Q w ≤ L*a := by
  have hpos := real_pos h.1
  rw [h.2.1] at hH hr hpos
  by_cases hex : ∃ x y, G.Adj x y
  · obtain ⟨x,y,hxy⟩ := hex
    have hqpos := preserver_weight_pos_of_adj hq.1 hw hxy
    have hrpos := preserver_weight_pos_of_adj hr.1 hpos hxy
    apply (div_le_iff₀ hqpos).mpr
    calc
      _ ≤ totalWeight H (realWeight xs) := totalWeight_mono_weights H
        (fun e he => (h.2.2 e (edgeSet_mono hH he)).1)
      _ ≤ L * totalWeight R (realWeight xs) := (div_le_iff₀ hrpos).mp hl
      _ ≤ L * totalWeight Q (realWeight xs) := mul_le_mul_of_nonneg_left (hr.2 _ hq.1) hL
      _ ≤ L * (a * totalWeight Q w) := by
        apply mul_le_mul_of_nonneg_left _ hL
        rw [← totalWeight_scale]
        exact totalWeight_mono_weights Q fun e he => (h.2.2 e (edgeSet_mono hq.1.1 he)).2
      _ = _ := by ring
  · have hbot : H = ⊥ := le_bot_iff.mp fun x y hxy => (hex ⟨x,y,hH hxy⟩).elim
    rw [competitiveLightness,hbot]
    simpa [totalWeight,SimpleGraph.edgeFinset] using mul_nonneg hL ha.le

set_option synthInstance.maxSize 4096 in
theorem bit_transfer (h : Encodes xs G w a) (hw : ∀ e ∈ G.edgeSet, 0 < w e)
    (ha : 0 < a) (hL : 0 ≤ L) (ht : 0 ≤ (introStretch eps k:ℝ))
    (hv : BitVerified xs q f k s eps L time A) :
    (∀ x : A.BitSource, (A.run (A.wordView x)).work ≤ time) ∧
    ∃ Q, IsMinimumFTPreserver G Q w q ∧ A.bitFailure (fun ys =>
      Valid ys ∧ ys.Sublist xs ∧ IsEFTSpanner G (graph ys) w ((introStretch eps k:ℝ)*a) f ∧
      competitiveLightness (graph ys) Q w ≤ L*a) ≤ ((n:ℝ)^s)⁻¹ := by
  obtain ⟨_,_,hc,R,hr,hp⟩ := hv
  obtain ⟨Q,hq⟩ := exists_minimum_preserver G w q
  refine ⟨hc,Q,hq,le_trans ?_ hp⟩
  let _ := A.fi
  let _ := A.de
  unfold Job.bitFailure
  dsimp only
  apply Law.prob_mono (Fair.bitsLaw (Fin n) A.J A.m A.w A.d)
  intro x bad good
  obtain ⟨ys,ho,hy,hs,hp',hl⟩ := good
  exact bad ⟨ys,ho,hy,hs,transfer_stretch h ht hp',transfer_light h hw ha hL hp'.1 hr hq hl⟩

end LightEFTSpanners.Raw.Binary
