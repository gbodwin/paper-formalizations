import OnlineReachabilityPreservers.TangleForest

/-! A global count of squared color loads, with one term for the diagonal. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Tangle
open Finset Raffle SharedBins
variable {V I Ω : Type*} [DecidableEq V] [Fintype V] [Fintype Ω] [Nonempty Ω]
  {q u : I → ℕ} {c : ∀ i, Ω → Fin (q i)}

omit [DecidableEq V] [Fintype V] in
theorem expand (s : Finset V) {r : ℕ} (f : V → Fin r) :
    squares s f = ∑ x ∈ s, ∑ y ∈ s, if f y = f x then 1 else 0 := by
  symm
  rw [← sum_fiberwise s f]
  refine sum_congr rfl fun b _ => ?_
  have h : ∀ x ∈ s.filter (fun x => f x = b),
      (∑ y ∈ s, if f y = f x then 1 else 0) = load s f b := by
    intro x m
    rw [(mem_filter.mp m).2,← sum_filter,sum_const,smul_eq_mul,mul_one]
    rfl
  rw [sum_congr rfl h,sum_const,smul_eq_mul,sq]
  rfl

theorem second (ok : Balanced c u) (i : I) (s : Finset V) :
    q i * (∑ f : V → Ω, squares s (c i ∘ f)) ≤
    Fintype.card (V → Ω) * (s.card^2 + q i * s.card) := by
  let N := Fintype.card (V → Ω)
  have one (x y : V) :
      q i * (∑ f : V → Ω, if c i (f y) = c i (f x) then 1 else 0) ≤
        N + if y = x then q i * N else 0 := by
    by_cases e : y = x
    · simp [e,N]
    have step := leaf ok i e (fun _ => 1) (by intros; rfl)
    simpa [N,e] using step.le
  have row (x : V) (m : x ∈ s) : q i * (∑ f : V → Ω, ∑ y ∈ s,
      if c i (f y) = c i (f x) then 1 else 0) ≤ s.card*N+q i*N := by
    rw [sum_comm,mul_sum]
    simpa [sum_add_distrib,m] using sum_le_sum (s := s) (fun y _ => one x y)
  simp_rw [expand,Function.comp_apply]
  rw [sum_comm,mul_sum]
  apply le_trans (sum_le_sum row)
  rw [sum_const,smul_eq_mul]
  unfold N
  exact le_of_eq (by ring)

end OnlineReachabilityPreservers.Tangle
