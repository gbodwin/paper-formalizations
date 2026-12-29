import SharpJob
namespace LightEFTSpanners.NativeWeighted.Layers.Sampler.Sharp
open Finset LightSpanners.FiniteSampling FiniteProbability
open scoped NNReal
variable {n m q b f a : ℕ}
variable {G : Graph (Fin n) (Fin m)} {w : Fin m → ℝ≥0} {t : ℝ≥0}
variable {A H : Ids m} {T : Fin (q+1) → Ids m} {es R : List (Fin m)} {e : Fin m}
attribute [local instance] Classical.propDecidable
variable {d : Rows n m} {r : ℚ}
open Raw Raw.Binary CorrectedRuntime

open Polynomial

def ClippedPaid (d : Rows n m) (A : Ids m) (r : ℚ) (b f q s limit : ℕ) :=
  ∃ u, Paid d (Tariff.clip d A q).1 r b f q s u ∧ Tariff.clipCharge d A q b + u ≤ limit

noncomputable def clippedLaw (d : Rows n m) (A : Ids m) (r : ℚ) (b f q s : ℕ) :=
  runLaw d (Tariff.clip d A q).1 r b f q s

theorem clipped_polynomial :
    ∃ P : Polynomial ℕ, ∀ {n m q b f s : ℕ} {d : Rows n m} {G : Graph (Fin n) (Fin m)}
      {A : Ids m} {w : Fin m → ℝ≥0} {t : ℝ≥0} {r : ℚ}, Represents d G w A b →
      (∀ x, x ∈ G.vertexSet) → (∀ e ∈ A, 0 < d.cost e) → Fits b r → (r:ℝ) = (t:ℝ) →
      1 < t → 2*f ≤ q →
      (∀ u v : Fin n, ∀ S ⊆ (Tariff.clip d A q).1, (∀ e ∈ S, G.IsLink e u v) → S.card ≤ q+1) ∧
      ClippedPaid d A r b f q s (P.eval (input n m b q s)) ∧
      (clippedLaw d A r b f q s).prob (fun o => ¬Good G w A q f t o) ≤ ((size n m:ℝ)^s)⁻¹ := by
  obtain ⟨P,hP⟩ := polynomial
  refine ⟨C 64*(X+C 1)^6+P,?_⟩
  intro n m q b f s d G A w t r hd hall hp hr ht hgt hf
  obtain ⟨⟨hs,he⟩,hc⟩ := Rows.clipped_spec hd q
  have hd' : Represents d G w (d.clipped A q) b :=
    ⟨fun e h => hd.link e (hs.1 h),fun e h => hd.distinct e (hs.1 h),
      fun e h => hd.weight e (hs.1 h),fun e h => hd.bits e (hs.1 h),hd.width⟩
  obtain ⟨hwork,hprob⟩ := hP (s:=s) hd' hall (fun e h => hp e (hs.1 h)) hr ht hgt hf
  unfold ClippedPaid clippedLaw
  rw [(Tariff.clip_spec d A q).1,eval_add,eval_mul,eval_C,eval_pow,eval_add,eval_X,eval_C]
  refine ⟨hc,⟨_,hwork,Nat.add_le_add_right ((Tariff.clip_bound d A q b).trans ?_) _⟩,?_⟩
  · unfold input;gcongr;omega
  · apply le_trans _ hprob
    apply Law.prob_mono
    intro o h hg
    obtain ⟨Y,hy,hspan,hcost⟩ := hg
    rw [he] at hcost
    exact h ⟨Y,hy,Clip.lift hs (by omega) hspan,hcost⟩

def Conclusion (G : Graph (Fin n) (Fin m)) (w : Fin m → ℝ≥0) (A : Ids m)
    (d : Rows n m) (r : ℚ) (b f q : ℕ) (t : ℝ≥0) (L : ℝ) (P : Polynomial ℕ) :=
  ∀ s : ℕ, ClippedPaid d A r b f q s (P.eval (input n m b q s)) ∧
    (clippedLaw d A r b f q s).prob (fun o => ¬ ∃ Y, o = some Y ∧
      IsEFTSpanner G w A Y f t ∧
      (totalWeight w Y:ℝ) ≤ (1+32*(divisor f:ℝ)*L/(quota q f:ℝ))*12*
        (minimumPreserverWeight G w A q:ℝ)) ≤ ((size n m:ℝ)^s)⁻¹

set_option maxHeartbeats 1800000 in
theorem theorem13 :
    ∃ P : Polynomial ℕ, ∀ {n m f k : ℕ} {E : ℝ},
    0 < n → 0 < f → 0 < k → 0 < E → ∀ (G : Graph (Fin n) (Fin m))
    (A : Ids m) (w : Fin m → ℝ≥0), (∀ x, x ∈ G.vertexSet) →
    (∀ e ∈ A, ∃ x y, G.IsLink e x y ∧ x ≠ y) → (∀ e ∈ A, 0 < w e) →
    let L := extremalLightness n ((1+E)*(2*(k:ℝ)))
    let U := 9+2048/E*(n:ℝ)^((k:ℝ)⁻¹)
    L ≤ U ∧
    ∃ (d : Rows n m) (v : Fin m → ℝ≥0) (b : ℕ) (r : ℚ) (t : ℝ≥0),
      Represents d G v A b ∧ Fits b r ∧ (∀ e ∈ A, 0 < d.cost e) ∧
      (∀ e ∈ A, w e ≤ v e ∧ v e ≤ (1+min (E.toNNReal) 1)*w e) ∧
      2*(k:ℝ)*(1+E)-1 ≤ r ∧ (t:ℝ) = (r:ℝ)*(1+min E 1) ∧
      (t:ℝ) ≤ (1+9*E)*(2*(k:ℝ)-1) ∧
      Conclusion G w A d r b f (2*f) t L P ∧
      ∀ D : ℝ, 0 < D → Conclusion G w A d r b f ⌊(2+D)*(f:ℝ)⌋₊ t L P := by
  obtain ⟨P,hP⟩ := clipped_polynomial
  refine ⟨P,?_⟩
  intro n m f k E hn _hf hk hE G A w hall hg hw L U
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hthreshold : 2 < (1+E)*(2*(k:ℝ)) := by nlinarith
  have hL : 0 ≤ L := extremalLightness_nonneg n hthreshold
  have hbound : L ≤ U := by
    let ep : ℝ≥0 := ⟨E,hE.le⟩
    have he : 0 < ep := hE
    unfold L U
    rw [← mul_assoc]
    exact (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)).trans
      (CorrectedIntro.extremal_envelope n he hk)
  obtain ⟨eps,he,he'⟩ := exists_rat_btwn (show E < 2*E by linarith)
  have hp : 0 < eps := by exact_mod_cast hE.trans he
  let r := introStretch eps k
  have hr : (r:ℝ)+1 = (1+(eps:ℝ))*(2*k) := introStretch_threshold _ _
  have hlo : (1+E)*(2*(k:ℝ)) ≤ (r:ℝ)+1 := by
    rw [hr];exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hr' : 1 < (r:ℝ) := by linarith
  let s : ℝ≥0 := ⟨r,by linarith⟩
  have hs : 1 < s := hr'
  let a : ℝ≥0 := 1+min E.toNNReal 1
  have ha' : (a:ℝ) = 1+min E 1 := by
    simp [a,Real.coe_toNNReal _ hE.le]
  have ha : 1 < a := by
    apply NNReal.coe_lt_coe.mp
    rw [ha',NNReal.coe_one]
    exact lt_add_of_pos_right _ (lt_min hE zero_lt_one)
  obtain ⟨d,v,b,hd,hbits,hpos,hscale⟩ := represent ha hw r hg hn
  have hstretch : ((s*a:ℝ≥0):ℝ) ≤ (1+9*E)*(2*(k:ℝ)-1) := by
    have h₁ : (r:ℝ) ≤ (1+2*(eps:ℝ))*(2*k-1) := by
      exact_mod_cast introStretch_le_twice hp.le hk
    have h₂ := mul_le_mul_of_nonneg_right (show 1+2*(eps:ℝ) ≤ 1+4*E by linarith)
      (show 0 ≤ 2*(k:ℝ)-1 by linarith)
    have h₃ : (1+4*E)*(1+min E 1) ≤ 1+9*E := by
      nlinarith [min_le_left E 1,min_le_right E 1]
    rw [NNReal.coe_mul,ha']
    exact (mul_le_mul_of_nonneg_right (h₁.trans h₂) (by positivity)).trans
      (by rw [mul_right_comm];exact mul_le_mul_of_nonneg_right h₃ (by linarith))
  have hsmall : extremalLightness n ((s+1:ℝ≥0):ℝ) ≤ L := by
    rw [NNReal.coe_add,NNReal.coe_one]
    exact girth_antitone n hthreshold hlo
  have allq (q : ℕ) (hq : 2*f ≤ q) : Conclusion G w A d r b f q (s*a) L P := by
    intro z
    obtain ⟨_,hwork,hprob⟩ := hP (s:=z) hd hall hpos hbits (show (r:ℝ) = (s:ℝ) from rfl) hs hq
    refine ⟨hwork,le_trans ?_ hprob⟩
    apply Law.prob_mono
    intro o badOut goodOut
    obtain ⟨Y,hy,hm⟩ := goodOut
    obtain ⟨hout,hcost⟩ := return_real hscale hs hm
    apply badOut
    refine ⟨Y,hy,hout,hcost.trans ?_⟩
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have h₀ := extremalLightness_nonneg n (show (2:ℝ) < ((s+1:ℝ≥0):ℝ) by
      exact_mod_cast (show (2:ℝ≥0) < s+1 by linarith))
    have h₂ : (a:ℝ) ≤ 2 := by rw [ha'];linarith [min_le_right E 1]
    rw [show (12:ℝ) = 6*2 by norm_num,← mul_assoc _ (6:ℝ) 2]
    gcongr
  exact ⟨hbound,d,v,b,r,s*a,hd,hbits,hpos,hscale,by linarith,by rw [NNReal.coe_mul,ha'];rfl,
    hstretch,allq _ le_rfl,fun _ h => allq _ (two_budgets h)⟩


end LightEFTSpanners.NativeWeighted.Layers.Sampler.Sharp
