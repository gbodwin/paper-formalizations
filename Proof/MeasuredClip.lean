import Measured
namespace LightEFTSpanners.NativeWeighted.Layers.Tariff
open Finset Raw Raw.Binary CorrectedRuntime
open scoped NNReal
variable {n m q b N : ℕ}
variable {d : Rows n m} {G : Graph (Fin n) (Fin m)} {A : Ids m}
variable {w : Fin m → ℝ≥0} {t : ℝ≥0} {r : ℚ}


def measuredClip (d : Rows n m) (A : Ids m) (q b : ℕ) (r : ℚ) :=
  let x := clip d A q
  let y := measuredJob d x.1 q b r
  let s := Meter.input n m b q
  (y.1,(8*s+x.2)*heavy (2*s+1)+y.2)

theorem measuredClip_spec (hd : Represents d G w A b) (hall : ∀ x, x ∈ G.vertexSet)
    (hp : ∀ e ∈ A, 0 < d.cost e) (q : ℕ) (r : ℚ) :
    Refines (measuredClip d A q b r) (clippedJob d A q b r) := by
  have hs := (Rows.clipped_spec hd q).1.1.1
  have hd' : Represents d G w (d.clipped A q) b :=
    ⟨fun e h => hd.link e (hs h),fun e h => hd.distinct e (hs h),
      fun e h => hd.weight e (hs h),fun e h => hd.bits e (hs h),hd.width⟩
  obtain ⟨he,hc⟩ := measuredJob_spec hd' hall (fun e h => hp e (hs h)) q r
  unfold Refines measuredClip clippedJob
  dsimp only
  rw [(clip_spec d A q).1]
  exact ⟨he,add_le_add (clip_bound d A q b) hc⟩

theorem measured_polynomial :
    ∃ P : Polynomial ℕ, ∀ {n m q b f : ℕ} {d : Rows n m} {G : Graph (Fin n) (Fin m)}
      {A : Ids m} {w : Fin m → ℝ≥0} {t : ℝ≥0} {r : ℚ}, Represents d G w A b →
      (∀ x, x ∈ G.vertexSet) → (∀ e ∈ A, 0 < d.cost e) → Fits b r → (r:ℝ) = (t:ℝ) →
      1 < t → 2*f ≤ q →
      (∀ u v : Fin n, ∀ S ⊆ (clip d A q).1, (∀ e ∈ S, G.IsLink e u v) → S.card ≤ q+1) ∧
      Meets G w A q f t (measuredClip d A q b r).1 ∧
      (measuredClip d A q b r).2 ≤ P.eval (Meter.input n m b q) := by
  obtain ⟨P,hP⟩ := polynomial_clipped_job
  refine ⟨P,?_⟩
  intro n m q b f d G A w t r hd hall hp hr ht hgt hf
  obtain ⟨hc,hs,hw⟩ := hP hd hall hp hr ht hgt hf
  obtain ⟨he,hcost⟩ := measuredClip_spec hd hall hp q r
  rw [he,(clip_spec d A q).1]
  exact ⟨hc,hs,hcost.trans hw⟩

end LightEFTSpanners.NativeWeighted.Layers.Tariff
