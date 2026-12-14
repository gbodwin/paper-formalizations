import OnlineReachabilityPreservers.RaffleSeed

/-! Counting common seeds under resampling at a single vertex. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Tangle
open Finset Raffle

variable {V I Ω : Type*} [DecidableEq V] [Fintype V] [Fintype Ω] [Nonempty Ω]
  {q u : I → ℕ} {c : ∀ i, Ω → Fin (q i)}

def exchange (x : V) : ((V → Ω) × Ω) ≃ ((V → Ω) × Ω) :=
  Equiv.mk (fun p => (Function.update p.1 x p.2,p.1 x))
    (fun p => (Function.update p.1 x p.2,p.1 x))
    (by rintro ⟨f,z⟩; simp) (by rintro ⟨f,z⟩; simp)

omit [Nonempty Ω] in
theorem resample (x : V) (F : (V → Ω) → ℕ) :
    ∑ f : V → Ω, ∑ z, F (Function.update f x z) = Fintype.card Ω * ∑ f, F f := by
  have eq := Equiv.sum_comp (exchange (Ω := Ω) x) (fun p => F p.1)
  simpa only [Fintype.sum_prod_type,exchange,Equiv.coe_fn_mk,sum_const,card_univ,
    smul_eq_mul,← mul_sum] using eq

theorem leaf (ok : Balanced c u) (i : I) {x y : V} (ne : x ≠ y)
    (F : (V → Ω) → ℕ) (off : ∀ f z, F (Function.update f x z) = F f) :
    q i * (∑ f : V → Ω, if c i (f x) = c i (f y) then F f else 0) = ∑ f, F f := by
  let H (f : V → Ω) := if c i (f x) = c i (f y) then F f else 0
  have cost (f : V → Ω) : ∑ z, H (Function.update f x z) = u i * F f := by
    simp only [H,Function.update_self,Function.update_of_ne ne.symm,off]
    rw [← sum_filter,sum_const,ok i _,smul_eq_mul]
  have h := resample x H
  simp_rw [cost] at h
  rw [← mul_sum,ok.size i,mul_assoc] at h
  have pos : 0 < u i := Nat.pos_of_mul_pos_right ((Fintype.card_pos (α := Ω)).trans_eq (ok.size i))
  exact Nat.eq_of_mul_eq_mul_left pos h.symm

end OnlineReachabilityPreservers.Tangle
