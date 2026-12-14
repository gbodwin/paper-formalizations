import OnlineReachabilityPreservers.RaffleSeed

/-! Balance all path-specific partitions simultaneously using the
sum of their second moments. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Raffle
open Finset SharedBins
variable {V I Ω : Type*} [DecidableEq V] [Fintype Ω] [Nonempty Ω]
  {q u : I → ℕ} {c : ∀ i, Ω → Fin (q i)}

variable [Fintype I]
theorem partial_sum (sets : I → Finset V) (ok : Balanced c u) (s : Finset V) :
    ∃ f : V → Ω, Fintype.card Ω*(∑ i, squares (s ∩ sets i) (c i ∘ f)) ≤
      ∑ i, (u i*((s ∩ sets i).card*((s ∩ sets i).card-1)) + Fintype.card Ω*(s ∩ sets i).card) := by
  let Q := Fintype.card Ω
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => Classical.arbitrary Ω,by simp [squares,load]⟩
  | @insert x s off ih =>
    obtain ⟨f,price⟩ := ih
    let S := univ.filter fun i => x ∈ sets i
    let A (i) := s ∩ sets i
    let B (i) := insert x s ∩ sets i
    obtain ⟨b,low⟩ := Raffle.choose ok A f S
    let g := Function.update f x b
    have delta (i) : squares (B i) (c i ∘ g) =
        squares (A i) (c i ∘ f) + if x ∈ sets i then 2*load (A i) (c i ∘ f) (c i b) + 1 else 0 := by
      have fresh : x ∉ A i := fun m => off (mem_inter.mp m).1
      have comp : c i ∘ g = Function.update (c i ∘ f) x (c i b) := by
        funext v
        by_cases h : v = x <;> simp [g,h]
      rw [comp]
      split
      · rename_i h
        have eq : B i = insert x (A i) := by ext v; simp [A,B]; grind
        rw [eq,← add_assoc]
        exact increment fresh _ _
      rename_i h
      have eq : B i = A i := by ext v; simp [A,B]; grind
      rw [eq,add_zero]
      exact update_out fresh _ _
    have budget (i) : u i*((A i).card*((A i).card-1)) + Q*(A i).card +
        (if x ∈ sets i then 2*(u i*(A i).card) + Q else 0) ≤ u i*((B i).card*((B i).card-1)) + Q*(B i).card := by
      split
      · rename_i h
        have eq : B i = insert x (A i) := by ext v; simp [A,B]; grind
        rw [eq,card_insert_of_notMem (fun m => off (mem_inter.mp m).1)]
        cases (A i).card <;> simp; nlinarith
      rename_i h
      have eq : B i = A i := by ext v; simp [A,B]; grind
      rw [eq,add_zero]
    refine ⟨g, le_trans ?_ (sum_le_sum fun i _ => budget i)⟩
    change Q*(∑ i, squares (B i) (c i ∘ g)) ≤ _
    simp_rw [delta]
    rw [sum_add_distrib,sum_add_distrib,mul_add]
    refine Nat.add_le_add price ?_
    rw [← sum_filter,← sum_filter,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum]
    change Q*(2*(∑ i ∈ S, load (A i) (c i ∘ f) (c i b)) + _) ≤ 2*(∑ i ∈ S, u i*(A i).card) + _
    simp only [sum_const,smul_eq_mul,mul_one,mul_add]
    rw [mul_left_comm Q 2]
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 low) (by exact le_of_eq (mul_comm ..))

end OnlineReachabilityPreservers.Raffle
