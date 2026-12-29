import IdClip
import IdTheorem13
namespace LightEFTSpanners.NativeWeighted.Layers
open Finset Raw Raw.Binary Polynomial
open scoped NNReal

def clippedJob {n m : ℕ} (d : Rows n m) (A : Ids m) (q b : ℕ) (r : ℚ) :=
  let z := job d (d.clipped A q) q b r
  (z.1,64*(Meter.input n m b q+1)^6+z.2)

/-- The preprocessing implementation clips original IDs. The polynomial
is uniform in n,m,b,f,q. The saturation branch costs polynomial in the
binary length of q, including when q exceeds the number of IDs. -/
theorem polynomial_clipped_job :
    ∃ P : Polynomial ℕ, ∀ {n m q b f : ℕ} {d : Rows n m} {G : Graph (Fin n) (Fin m)}
      {A : Ids m} {w : Fin m → ℝ≥0} {t : ℝ≥0} {r : ℚ}, Represents d G w A b →
      (∀ x, x ∈ G.vertexSet) → (∀ e ∈ A, 0 < d.cost e) → Fits b r → (r:ℝ) = (t:ℝ) →
      1 < t → 2*f ≤ q →
      (∀ u v : Fin n, ∀ S ⊆ d.clipped A q, (∀ e ∈ S, G.IsLink e u v) → S.card ≤ q+1) ∧
      Meets G w A q f t (clippedJob d A q b r).1 ∧
      (clippedJob d A q b r).2 ≤ P.eval (Meter.input n m b q) := by
  obtain ⟨P,hP⟩ := polynomial_job
  refine ⟨C 64*(X+C 1)^6+P,?_⟩
  intro n m q b f d G A w t r hd hv hp hr ht hgt hf
  obtain ⟨⟨hs,he⟩,hc⟩ := Rows.clipped_spec hd q
  have hd' : Represents d G w (d.clipped A q) b :=
    ⟨fun e h => hd.link e (hs.1 h),fun e h => hd.distinct e (hs.1 h),
      fun e h => hd.weight e (hs.1 h),fun e h => hd.bits e (hs.1 h),hd.width⟩
  obtain ⟨⟨hout,hcost⟩,hwork⟩ := hP hd' hv (fun e h => hp e (hs.1 h)) hr ht hgt hf
  rw [he] at hcost
  refine ⟨hc,⟨Clip.lift hs (by omega) hout,hcost⟩,?_⟩
  rw [eval_add,eval_mul,eval_C,eval_pow,eval_add,eval_X,eval_C]
  exact Nat.add_le_add_left hwork _
end LightEFTSpanners.NativeWeighted.Layers
