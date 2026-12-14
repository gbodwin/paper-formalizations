import OnlineReachabilityPreservers.CommonPartitionCleaning

/-! One common coloring with a second moment estimate. Add points one
at a time, choosing a color with at most the average increase in cost. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.SharedBins
open Finset
variable {V I : Type*} [DecidableEq V] [Fintype I] {r : ℕ}

def load (s : Finset V) (f : V → Fin r) (b : Fin r) := (s.filter fun x => f x = b).card

omit [DecidableEq V] in
theorem total (s : Finset V) (f : V → Fin r) : ∑ b, load s f b = s.card :=
  (card_eq_sum_card_fiberwise (f := f) (t := univ) (fun _ _ => mem_univ _)).symm

def squares (s : Finset V) (f : V → Fin r) := ∑ b, (load s f b)^2

theorem increment {s : Finset V} {x : V} (off : x ∉ s) (f : V → Fin r) (b : Fin r) :
    squares (insert x s) (Function.update f x b) = squares s f + 2*load s f b + 1 := by
  have cnt (a) : load (insert x s) (Function.update f x b) a =
      load s f a + if b = a then 1 else 0 := by
    have eq : s.filter (fun v => Function.update f x b v = a) = s.filter (fun v => f v = a) := by
      apply filter_congr
      intro v m
      rw [Function.update_of_ne (show v ≠ x by rintro rfl; contradiction)]
    unfold load
    rw [filter_insert,eq,Function.update_self]
    split
    · rw [card_insert_of_notMem (fun m => off (mem_filter.mp m).1)]
    simp
  have term (a) : (load (insert x s) (Function.update f x b) a)^2 =
      (load s f a)^2 + if b = a then 2*load s f b + 1 else 0 := by
    rw [cnt]
    split
    · subst a; ring
    simp
  unfold squares
  simp_rw [term]
  rw [sum_add_distrib]
  simp [add_assoc]

theorem update_out {s : Finset V} {x : V} (off : x ∉ s) (f : V → Fin r) (b : Fin r) :
    squares s (Function.update f x b) = squares s f := by
  unfold squares load
  refine sum_congr rfl fun a _ => ?_
  congr 2
  apply filter_congr
  intro v m
  rw [Function.update_of_ne (show v ≠ x by rintro rfl; contradiction)]

end OnlineReachabilityPreservers.SharedBins
