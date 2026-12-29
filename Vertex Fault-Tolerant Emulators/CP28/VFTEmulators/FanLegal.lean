import VFTEmulators.FanDistance
namespace VFTEmulators.Online
open Finset Node Job
open scoped ENNReal
noncomputable section
variable {m d : ℕ} {c : Tape m d} {x y : Node m} {F : Finset (Node m)} {i : Fin m}

theorem forced (r : Job m) (chosen : take c r) :
    forces (G m) (H c r) unitW 2 5 (ends r).1 (ends r).2 (faults r) := by
  refine ⟨?_,?_,?_,?_⟩
  · cases r <;> simp [faults]
  · cases r <;> simp [ends,faults]
  · cases r <;> simp [ends,faults]
  rw [unitW,mul_one]
  by_cases br : r = bridge
  · subst r; simpa [ends,faults] using bridge_far c
  by_cases te : r = test
  · subst r; simpa [ends,faults] using test_far c
  have ne := (well m).2.2 r
  apply lt_of_lt_of_le (ENNReal.natCast_lt_top _)
  apply le_dist
  intro a p
  have aux : ∀ x y, x = (ends r).1 → y = (ends r).2 → ∀ a,
      Route (H c r) (dist (G m) unitW (faults r)) (faults r) x y a → False := by
    intro x y hx hy _ q
    cases q with
    | nil => exact ne (hx.symm.trans hy)
    | cons _ e tail => exact no_link br te chosen (hx ▸ e.2) tail.start
  exact (aux _ _ rfl rfl _ p).elim

theorem step_one (hx : x ∉ F) (hy : y ∉ F) (ne : x ≠ y)
    (mem : s(x,y) ∈ G m) (inH : s(x,y) ∈ H c (spoke i)) :
    cost (G m) (H c (spoke i)) unitW F x y ≤ 1 :=
  (edge _ hx hy ⟨ne,inH⟩).trans (edge unitW hx hy ⟨ne,mem⟩)

theorem skipped (hit : success c i) :
    covered (G m) (H c (spoke i)) unitW 2 5 (leaf i) u := by
  intro F size hx hu
  rw [unitW,mul_one]
  let w := dist (G m) unitW F
  let J := H c (spoke i)
  by_cases ha : a ∉ F
  · have p := step_one (c := c) (i := i) hx ha (by simp) (input_mem (root i))
      (earlier c (j := root i) (i := spoke i) trivial (by simp [time]))
    have q := step_one (c := c) (i := i) hu ha (by simp) (input_mem (anchor (m := m)))
      (earlier c (j := anchor) (i := spoke i) trivial (by simp [time]; omega))
    rw [show cost (G m) J unitW F u a = cost (G m) J unitW F a u from
      cost_swap _ _ (fun _ => 1) _ _ _] at q
    exact (tri J w F _ a _).trans ((add_le_add p q).trans (by norm_num))
  by_cases hz : z ∉ F
  · have p := step_one (c := c) (i := i) hx hz (by simp) (input_mem (twig i))
      (earlier c (j := twig i) (i := spoke i) trivial (by simp [time]; omega))
    have q := step_one (c := c) (i := i) hz hu (by simp) (input_mem (trunk (m := m)))
      (earlier c (j := trunk) (i := spoke i) trivial (by simp [time]; omega))
    exact (tri J w F _ z _).trans ((add_le_add p q).trans (by norm_num))
  have eq : ({a,z} : Finset (Node m)) = F := eq_of_subset_of_card_le
    (by intro x h; simp at h; grind) (by simpa using size)
  have ht : t ∉ F := by rw [← eq]; simp
  have hb : b ∉ F := by rw [← eq]; simp
  have bu := step_one (c := c) (i := i) hb hu (by simp) (input_mem (brace (m := m)))
    (earlier c (j := brace) (i := spoke i) trivial (by simp [time]; omega))
  have bt := step_one (c := c) (i := i) hb ht (by simp) (input_mem (stem (m := m)))
    (earlier c (j := stem) (i := spoke i) trivial (by simp [time]; omega))
  have back : w u b ≤ 1 :=
    edge unitW hu hb (Adj.rev ⟨by simp,input_mem (brace (m := m))⟩)
  have first : w (leaf i) u ≤ 1 := edge unitW hx hu ⟨by simp,input_mem (spoke i)⟩
  have final : w b t ≤ 1 := edge unitW hb ht ⟨by simp,input_mem (stem (m := m))⟩
  have direct : Adj J (leaf i) t := ⟨by simp,bridge_before (i := spoke i)
    (by simp [time]; omega) hit⟩
  have via := (tri (G m) unitW F (leaf i) u t).trans (add_le_add first
    ((tri _ _ F u b t).trans (add_le_add back final)))
  have bonus := (edge w hx ht direct).trans via
  have ret : dist J w F t b ≤ 1 := (cost_swap (G m) J (fun _ => 1) F t b).le.trans bt
  exact (tri J w F _ t _).trans ((add_le_add bonus
    ((tri J w F t b u).trans (add_le_add ret bu))).trans (by norm_num))

theorem legal (c : Tape m d) : (plan m).Legal (record c) c 2 := by
  refine ⟨well m,?_⟩
  intro r
  refine ⟨fun take => forced r take,?_⟩
  intro skip
  change ¬ take c r at skip
  cases r <;> simp [take] at skip
  exact skipped skip

end
end VFTEmulators.Online
