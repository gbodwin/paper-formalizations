import VoteJob
namespace LightEFTSpanners.NativeWeighted.Layers.Sampler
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

end LightEFTSpanners.NativeWeighted.Layers.Sampler
