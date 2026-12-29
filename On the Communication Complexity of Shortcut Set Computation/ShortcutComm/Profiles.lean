import ShortcutComm.Lower
import Mathlib.Data.Fintype.Sets

/-! A fixed random tape gives a deterministic protocol. Even if the
space of tapes is infinite, there are finitely many joint vectors of
success indicators. The induced distribution on those vectors is all
the probability data required below. -/

namespace ShortcutComm
noncomputable section
open Classical

namespace PublicTapes
variable {Ω : Type} {n D : ℕ} (p : Ω → Task (Fin n))

/-- Each vector records agreement and validity for **every** input pair,
including pairs outside the promise. -/
def Profile (p : Ω → Task (Fin n)) (D : ℕ) :=
  {f : Input n → Input n → Prop // ∃ ω : Ω, Success (p ω) D = f}

instance profileFinite : Fintype (Profile p D) := by
  unfold Profile
  infer_instance

def select (t : Profile p D) := p (Classical.choose t.property)

theorem select_exact (t : Profile p D) : Success (select p t) D = t.val :=
  Classical.choose_spec t.property

/-- The distribution is specified on the joint success partition, with
arbitrary real weights. The tape space itself needs no finiteness. -/
def Works (D : ℕ) (μ : Law (Profile p D)) (ρ : ℝ) (promise : Input n → Prop) :=
  ∀ A B, promise (A ⊔ B) → 1 - ρ ≤ μ.chance (fun t => t.val A B)

theorem compress {μ : Law (Profile p D)} {ρ : ℝ} {promise : Input n → Prop} {q : ℕ}
    (hs : Works p D μ ρ promise) (hc : CappedCost p q promise) :
    Solves μ (select p) D ρ promise ∧ CappedCost (select (D := D) p) q promise := by
  constructor
  · intro A B h
    simp only [select_exact]
    exact hs A B h
  · exact fun t A B h => hc _ A B h

end PublicTapes

/-- Arbitrary public tapes. The promise can be the DAG promise, the
unrestricted domain, or any domain containing every DAG. -/
theorem lower_tapes (c : ℕ) (hc : 1 ≤ c) {ρ : ℝ} (h0 : 0 ≤ ρ) (hr : ρ < 1/2) :
    ∃ δ b : ℝ, 0 < δ ∧ 0 < b ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ D : ℕ, 1 ≤ D → (D:ℝ) ≤ δ * n →
      ∀ {Ω : Type} (p : Ω → Task (Fin n)) (μ : Law (PublicTapes.Profile p D))
        (q : ℕ) (promise : Input n → Prop), (∀ G, DAG G → promise G) →
        PublicTapes.Works p D μ ρ promise → CappedCost p q promise → b * target c n D ≤ q := by
  obtain ⟨δ,b,hδ,hb,n₀,hw⟩ := lower_dag c hc h0 hr
  refine ⟨δ,b,hδ,hb,n₀,?_⟩
  intro n hn D hD hu Ω p μ q promise ha hs hq
  obtain ⟨he,ht⟩ := PublicTapes.compress p hs hq
  exact hw n hn D hD hu μ (PublicTapes.select p) q (fun A B h => he A B (ha _ h))
    (fun t A B h => ht t A B (ha _ h))

end
end ShortcutComm
