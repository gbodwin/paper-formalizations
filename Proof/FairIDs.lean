import IdLaw
import Estimates
namespace LightEFTSpanners.NativeWeighted.Layers.Sampler
open Finset LightSpanners.FiniteSampling FiniteProbability
open scoped NNReal
variable {n m q b f a : ℕ}
variable {G : Graph (Fin n) (Fin m)} {w : Fin m → ℝ≥0} {t : ℝ≥0}
variable {A H : Ids m} {T : Fin (q+1) → Ids m} {es R : List (Fin m)} {e : Fin m}
attribute [local instance] Classical.propDecidable

open Fair BernoulliFlags

abbrev Bits (m q a l u : ℕ) := Fin l → Fin (q+1) → Fin a → Fin m → Word u

noncomputable def random (m q a l u : ℕ) : Law (Bits m q a l u) :=
  productLaw (productLaw (productLaw (productLaw (words u))))

def unpack (m q a l u f : ℕ) : Decoder (Bits m q a l u) (Tape m q a l) :=
  (((((toss (divisor f) u).batch (Fin m)).map selected).batch (Fin a)).batch
    (Fin (q+1))).batch (Fin l)

def volume (m q a l : ℕ) := m*a*(q+1)*l

theorem select_ids (m f : ℕ) :
    (productLaw (J:=Fin m) (Fair.coin (divisor f) (div_two f))).map selected = coinLaw m f := by
  unfold Law.map Law.bind coinLaw
  congr 1
  funext S
  rw [sum_eq_single (flags S)]
  · have h := productMass_eq (1/(divisor f:ℝ)) (flags S)
    rw [selected_flags] at h
    simp only [Law.pure,selected_flags,ite_true,mul_one]
    exact h
  · intro v _ hv
    have hn : S ≠ selected v := fun he => hv (by rw [he,flags_selected])
    simp [Law.pure,hn]
  · simp

theorem unpack_spec (m q a l u f : ℕ) :
    Simulates (unpack m q a l u f) (random m q a l u)
      (productLaw (batch m q a f)) (Fair.rate (divisor f) u ^ volume m q a l) := by
  have h := ((toss_simulates (divisor f) u (div_two f)).batch (J:=Fin m)).map selected
  rw [select_ids] at h
  have g := ((h.batch (J:=Fin a)).batch (J:=Fin (q+1))).batch (J:=Fin l)
  simp only [Fintype.card_fin] at g
  rw [volume,pow_mul,pow_mul,pow_mul]
  exact g

def bits (N m q a l f s : ℕ) := Fair.width N (divisor f) s (volume m q a l)

theorem fair_bound {N l s : ℕ} (hN : 2 ≤ N) (P : Tape m q a l → Prop)
    (h : (productLaw (batch m q a f)).prob P ≤ ((N:ℝ)^(s+1))⁻¹) :
    let u := bits N m q a l f s
    let dec := unpack m q a l u f
    (random m q a l u).prob (fun x => dec.ok x ≠ true ∨ P (dec.value x)) ≤ ((N:ℝ)^s)⁻¹ := by
  let u := bits N m q a l f s
  dsimp only
  rw [(unpack_spec m q a l u f).failure P]
  apply le_trans _ (Fair.combine N s hN)
  refine add_le_add (Fair.rejection_bound N (divisor f) s _ hN (div_two f)) ?_
  exact (mul_le_of_le_one_left ((productLaw (batch m q a f)).prob_nonneg P)
    (pow_le_one₀ (rate_bounds (divisor f) u).1 (rate_bounds (divisor f) u).2)).trans h

end LightEFTSpanners.NativeWeighted.Layers.Sampler
