import VFTEmulators.ScanPolicy
namespace VFTEmulators.Gadget
open Finset N FilterFan
open scoped Classical ENNReal
noncomputable section
variable {m p d b : ℕ} (J : Net m) (R : Finset (Coin (N m p)))

variable (b : ℕ) (c : PathCoins (N m p) d)
def realize (p : ℕ) (S : Graph (N m p)) (F : Sym2 (N m p) → Finset (N m p)) :
    Inter.View (N m p) S 3 where
  G := S
  π := id
  rank := rank J
  F := F
  inj := (unique J).injOn
  inc := by intro e a;rw [flat];exact a
  unique := by intro e _ g _ eq;simpa only [flat] using eq

def counter (τ : ℕ) :=
  let D := realize J p (run J b c (queue J p)).1.toFinset (policy J b c)
  ∑ ij ∈ Chrono.psi D τ 2 (last m p),
    (Chrono.localWords (pastState J b c (last m p)).1 b 2 ij).card
theorem counterEq (big : 3*m+6 < b) (τ : ℕ) :
    counter J b c τ = mass J (picked J c) τ b := by
  unfold counter
  rw [finalSpan J b c big,faultEq J b c big,sequenceEq J b c big];rfl
def outcome (s : ℕ) :=
  last m p ∈ (run J b c (queue J p)).1.toFinset ∧ policy J b c (last m p) = {w,z} ∧
    (∀ e ∈ (run J b c (queue J p)).1.toFinset, actualPredicate J b c e (policy J b c e)) ∧
    ∀ τ, s*(s^42)^2 ≤ 16*counter J b c τ
theorem transferMass {s : ℕ} (big : 3*m+6 < b) (yes : forcesMass J (picked J c) s) :
    outcome J b c s := by
  refine ⟨?_,?_,actualSound J b c big,?_⟩
  · rw [finalSpan J b c big];exact yes.1
  · rw [faultEq J b c big];exact yes.2.1
  intro τ
  rw [counterEq J b c big]
  exact yes.2.2.2 τ b big

theorem simulation (big : 3*m+6 < b) :
    (∀ e : Sym2 (N m p), (pastState J b c e).1.toFinset = prior J (picked J c) e ∧
       agree (pastState J b c e).2 (H J (picked J c) e) ∧
       (e ∈ input J p → (Gate J (pastState J b c e).2 e ↔ e ∈ span J (picked J c)))) ∧
    (run J b c (queue J p)).1.toFinset = span J (picked J c) ∧
    policy J b c = chosen J (picked J c) ∧
    (∀ τ, counter J b c τ = mass J (picked J c) τ b) ∧
    agree (run J b c (queue J p)).2
      (mix (draws (rank J) c) (span J (picked J c))) := by
  refine ⟨fun e => ⟨history J b c big e,allReady J b c big e,
    fun h => transition J b c h (allReady J b c big e)⟩,finalSpan J b c big,
    faultEq J b c big,counterEq J b c big,?_⟩
  have r := reconstruct J b c big _ _ (seqOrder J) (queueInitial J).2.1
  rw [finalSpan J b c big] at r
  exact r

end
end VFTEmulators.Gadget
