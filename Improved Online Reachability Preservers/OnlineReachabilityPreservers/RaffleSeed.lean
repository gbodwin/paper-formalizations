import OnlineReachabilityPreservers.SharedBinsQuota

/-! One seed per vertex, read using different balanced maps at different paths. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Raffle
open Finset SharedBins
variable {V I Ω : Type*} [Fintype Ω] [Nonempty Ω]
  {q u : I → ℕ} {c : ∀ i, Ω → Fin (q i)}

omit [Nonempty Ω] in
def Balanced (c : ∀ i, Ω → Fin (q i)) (u : I → ℕ) :=
  ∀ i b, (univ.filter fun z => c i z = b).card = u i

omit [Nonempty Ω] in
theorem Balanced.sum (ok : Balanced c u) (i : I) (f : Fin (q i) → ℕ) :
    ∑ z, f (c i z) = u i * ∑ b, f b := by
  rw [← sum_fiberwise univ (c i),mul_sum]
  refine sum_congr rfl fun b _ => ?_
  calc
    _ = ∑ _z ∈ univ.filter (fun z => c i z = b), f b :=
      sum_congr rfl fun z m => congrArg f (mem_filter.mp m).2
    _ = _ := by rw [sum_const,ok i b,smul_eq_mul]

omit [Nonempty Ω] in
theorem Balanced.size (ok : Balanced c u) (i : I) : Fintype.card Ω = u i * q i := by
  simpa using ok.sum i (fun _ => 1)

theorem choose (ok : Balanced c u) (s : I → Finset V) (f : V → Ω) (S : Finset I) :
    ∃ z, Fintype.card Ω * (∑ i ∈ S, load (s i) (c i ∘ f) (c i z)) ≤
      ∑ i ∈ S, u i * (s i).card := by
  let price (z : Ω) := ∑ i ∈ S, load (s i) (c i ∘ f) (c i z)
  obtain ⟨z,_,low⟩ := exists_min_image univ price univ_nonempty
  refine ⟨z,?_⟩
  calc
    _ = ∑ _ : Ω, price z := by simp [price]
    _ ≤ ∑ b, price b := sum_le_sum low
    _ = _ := by
      unfold price
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [ok.sum i (load (s i) (c i ∘ f)),total]

end OnlineReachabilityPreservers.Raffle
