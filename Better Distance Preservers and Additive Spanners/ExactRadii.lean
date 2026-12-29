import Selection

namespace Better.Balls
open Finset
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {β : ℝ} {a : ℕ}
    {S : Finset V} {R : V → ℕ}

/-- Uniform integrality at all stages holds exactly for half-integral targets. -/
theorem integral_stages (β : ℝ) :
    (∀ t : ℕ, ∃ k : ℕ, 2*(β*4^t) = (k:ℝ)) ↔ ∃ j : ℕ, 2*β = (j:ℝ) := by
  constructor
  · intro h
    simpa using h 0
  rintro ⟨j,eq⟩ t
  exact ⟨j*4^t,by rw [← mul_assoc,eq];push_cast;rfl⟩

/-- Check the actual selected centers, even if earlier candidates were nonintegral.
The literal radius and both balls then agree exactly. -/
theorem LiteralCover.exact {t : V → ℕ}
    (run : LiteralCover G β a S R) (stops : ∀ x, StopAt G x β a (t x))
    (ok : ∀ x ∈ S, ∃ k : ℕ, 2*(β*4^(t x)) = (k:ℝ)) :
    Select G (fun x => β*4^(t x)) univ S ∧
    ∀ x ∈ S, let p := β*4^(t x)
      (R x:ℝ) = 2*p ∧ ball G x (R x) = realBall G x (2*p) ∧
      ball G x (2*R x) = realBall G x (4*p) := by
  obtain ⟨u,good,sel,eq⟩ := run
  have tu : u = t := funext fun x => (good x).1.unique (stops x)
  subst u
  refine ⟨sel,?_⟩
  intro x hx p
  obtain ⟨k,h⟩ := ok x hx
  change 2*p = (k:ℝ) at h
  have r : R x = k := (eq x).trans (by change ⌊2*p⌋₊ = k;rw [h,Nat.floor_natCast])
  have outer : 4*p = ((2*k:ℕ):ℝ) := by push_cast;linarith
  rw [r]
  unfold realBall
  rw [h,outer,Nat.floor_natCast,Nat.floor_natCast]
  exact ⟨rfl,rfl,rfl⟩

theorem LiteralCover.half (run : LiteralCover G β a S R) (ok : ∃ j : ℕ, 2*β = (j:ℝ)) :
    ∃ t : V → ℕ, (∀ x, StopAt G x β a (t x)) ∧ Select G (fun x => β*4^(t x)) univ S ∧
    ∀ x ∈ S, let p := β*4^(t x)
      (R x:ℝ) = 2*p ∧ ball G x (R x) = realBall G x (2*p) ∧
      ball G x (2*R x) = realBall G x (4*p) := by
  obtain ⟨t,good,_⟩ := id run
  have st := fun x => (good x).1
  exact ⟨t,st,run.exact st (fun x _ => (integral_stages β).mpr ok (t x))⟩
end Better.Balls
