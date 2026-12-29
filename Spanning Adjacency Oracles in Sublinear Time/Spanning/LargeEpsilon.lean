import Spanning.DenseFull

namespace Spanning.Lower
open Finset
variable {n p y C : ℕ}

/- Certificate for k=1, with simultaneous time and size success. -/
open Classical in
noncomputable def timelyCertificate (s : Scheme n y 0) (I : Input n) (p ε : ℕ) :=
  s.coins.filter fun w => ((s.program w).run I).2 ≤ p ∧
    ∃ H, Certificate I.graph H 1 ∧ H.card ≤ (1+ε)*n ∧
      ∀ x z, key x z ∈ I.graph → (respond I (s.program w) x z = true ↔ key x z ∈ H)

theorem trim_certificate (s : Scheme n y 0) (I : Input n) (p ε : ℕ) :
    (timelyCertificate s I p ε).card ≤ (wins (clipped p s) I ((1+ε)*n) true).card := by
  classical
  apply card_le_card
  intro w hw
  obtain ⟨mem,h,H,cert,small,corr⟩ := mem_filter.mp hw
  refine mem_filter.mpr ⟨mem,H,certificate_one.mp cert,small,?_⟩
  intro a b prom
  change respond I (stopAt p (s.program w)) a b = true ↔ _
  rw [respond,stopAt_exact _ _ h]
  exact corr a b (prom rfl)

/-- At ε=t and n=t² the joint guarantee fails even on connected dense inputs.
This concerns the promised-edge oracle with no subsequent probes. -/
theorem no_uniform_certificate (A C d : ℕ) :
    ∃ N : ℕ, ∀ t ≥ N, ∀ p y : ℕ, ∀ s : Scheme (t^2) y 0,
      p ≤ A*t*(1+Nat.clog 2 (t^2))^d →
      ¬ ∀ I : Input (t^2), DenseBand I → (∀ x z, Reach I.graph x z) →
        s.coins.card ≤ C*(timelyCertificate s I p t).card := by
  obtain ⟨N,g⟩ := Exposure.eventual_polylog ((512*C*A)^2) (d*2)
  refine ⟨N+256*C+32*C+16,fun t ht p y s hp good => ?_⟩
  let L := (1+Nat.clog 2 (t^2))^d
  have tp : 1 ≤ t := by omega
  have tsq : t ≤ t^2 := by nlinarith
  have h : (512*C*A*L)^2 ≤ t^2 := by
    unfold L
    rw [mul_pow,← pow_mul]
    exact g _ (by omega)
  have l : 512*C*A*L ≤ t := by nlinarith
  have small : 128*C*((1+t)*t^2) ≤ (t^2)^2 := by
    rw [← mul_assoc, sq (t^2)]
    apply Nat.mul_le_mul_right
    nlinarith [show 256*C ≤ t by omega]
  have u : t^2 ≤ 192*C*p := by
    let F := Frame.make (show 4*(t^2/4) ≤ t^2 by omega)
    apply linear_arithmetic (by omega) small
    apply frame_count F (clipped p s)
    intro σ z
    have b := good (F.test σ z) (F.dense (by omega) σ z) (joined_connected (F.split σ z))
    exact b.trans (Nat.mul_le_mul_left _ (trim_certificate ..))
  have v : 2*(192*C*p) ≤ t^2 := by
    calc
      _ ≤ 2*(192*C*(A*t*L)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hp)
      _ ≤ 512*C*A*L*t := by linarith [Nat.zero_le (C*A*L*t)]
      _ ≤ t^2 := by rw [sq];exact Nat.mul_le_mul_right _ l
  omega

end Spanning.Lower
