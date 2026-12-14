import OnlineReachabilityPreservers.SharedBinsStep

/-! A single assignment of colors works for a whole indexed collection of sets. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.SharedBins
open Finset
variable {V I : Type*} [DecidableEq V] [Fintype I] {r : ℕ}

omit [DecidableEq V] [Fintype I] in
theorem choose_color (s : I → Finset V) (f : V → Fin r) (S : Finset I) (pos : 0 < r) :
    ∃ b, r*(∑ i ∈ S, load (s i) f b) ≤ ∑ i ∈ S, (s i).card := by
  let cost (a) := ∑ i ∈ S, load (s i) f a
  obtain ⟨b,_,low⟩ := exists_min_image univ cost ⟨⟨0,pos⟩,mem_univ _⟩
  refine ⟨b,?_⟩
  calc
    _ = ∑ _ : Fin r, cost b := by simp [cost]
    _ ≤ ∑ a, cost a := sum_le_sum low
    _ = _ := by unfold cost; rw [sum_comm]; simp_rw [total]

theorem partial_moment (sets : I → Finset V) (pos : 0 < r) (s : Finset V) :
    ∃ f : V → Fin r, r*(∑ i, squares (s ∩ sets i) f) ≤
      ∑ i, ((s ∩ sets i).card^2 + r*(s ∩ sets i).card) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0,pos⟩,by simp [squares,load]⟩
  | @insert x s off ih =>
    obtain ⟨f,ok⟩ := ih
    let S := univ.filter fun i => x ∈ sets i
    let A (i) := s ∩ sets i
    let B (i) := insert x s ∩ sets i
    obtain ⟨b,low⟩ := choose_color A f S pos
    let g := Function.update f x b
    have delta (i) : squares (B i) g =
        squares (A i) f + if x ∈ sets i then 2*load (A i) f b + 1 else 0 := by
      have fresh : x ∉ A i := fun m => off (mem_inter.mp m).1
      split
      · rename_i h
        have eq : B i = insert x (A i) := by ext v; simp [A,B]; grind
        rw [eq,← add_assoc]
        exact increment fresh f b
      rename_i h
      have eq : B i = A i := by ext v; simp [A,B]; grind
      rw [eq,add_zero]
      exact update_out fresh f b
    have budget (i) : (A i).card^2 + r*(A i).card +
        (if x ∈ sets i then 2*(A i).card + r else 0) ≤ (B i).card^2 + r*(B i).card := by
      split
      · rename_i h
        have eq : B i = insert x (A i) := by ext v; simp [A,B]; grind
        rw [eq,card_insert_of_notMem (fun m => off (mem_inter.mp m).1)]
        nlinarith
      rename_i h
      have eq : B i = A i := by ext v; simp [A,B]; grind
      rw [eq,add_zero]
    refine ⟨g, le_trans ?_ (sum_le_sum fun i _ => budget i)⟩
    change r*(∑ i, squares (B i) g) ≤ _
    simp_rw [delta]
    rw [sum_add_distrib,sum_add_distrib,mul_add]
    refine Nat.add_le_add ok ?_
    rw [← sum_filter,← sum_filter,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum]
    change r*(2*(∑ i ∈ S, load (A i) f b) + _) ≤ 2*(∑ i ∈ S, (A i).card) + _
    simp only [sum_const,smul_eq_mul,mul_one,mul_add]
    rw [mul_left_comm r 2]
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 low) (by exact le_of_eq (mul_comm ..))

theorem moment [Fintype V] (sets : I → Finset V) (pos : 0 < r) :
    ∃ f : V → Fin r, r*(∑ i, squares (sets i) f) ≤
      ∑ i, ((sets i).card^2 + r*(sets i).card) := by
  simpa only [univ_inter] using partial_moment sets pos univ

end OnlineReachabilityPreservers.SharedBins
