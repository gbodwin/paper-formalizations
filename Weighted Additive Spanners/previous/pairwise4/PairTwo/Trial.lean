import PairTwo.Greedy
open Finset
namespace WA.Exec.Pair
variable {V : Type} [LinearOrder V] [Fintype V] {N : Network V} {P : Finset (V × V)} {q : ℕ}
local notation "n" => Fintype.card V

theorem trial_sub (N : Network V) (hp : #P ≤ q^3) (R : Finset V) :
    trial N P q R ⊆ N.E :=
  union_subset (base_spec N hp).1 (Two.forest_spec N R).1

/-- The finite law is attached directly to the executable graph. -/
theorem trial_spec (N : Network V) (hn : 0 < n) (hq : 0 < q) (hp : #P ≤ q^3) :
    Trial (bern V (rate q n)) (trial N P q) N.real P (3*n*q) (2*N.real.W) := by
  let μ := bern V (rate q n)
  obtain ⟨_,size,buy⟩ := base_spec N hp
  refine ⟨trial_sub N hp,?_,?_⟩
  · have tc : μ.avg (fun R => (#(Two.forest N R):ℝ)) ≤ (q:ℝ)*n := by
      apply le_trans _ (mul_le_mul_of_nonneg_right (mean_le q hn) (Nat.cast_nonneg _))
      rw [← Law.scale]
      exact μ.mono (fun R => by exact_mod_cast (Two.forest_spec N R).2.1)
    have m := add_le_add ((μ.const (#(base N P q):ℝ)).le) tc
    rw [← Law.add] at m
    apply le_trans _ (m.trans (show _ ≤ ((3*n*q:ℕ):ℝ) from by
      have t := Nat.cast_le (α := ℝ) |>.mpr size
      push_cast at t ⊢
      linarith))
    exact μ.mono (fun R => by unfold trial; exact_mod_cast card_union_le (base N P q) (Two.forest N R))
  intro p mem
  by_cases ready : Ready N.real (initial N q) (n/q^2) p
  · refine le_trans (by norm_num : (1:ℝ)/49 ≤ 1) (Law.surely _ _ ?_).symm.le
    exact fun _ _ => ((buy p mem ready).mono subset_union_left).weaken (by linarith [N.real.nonneg])
  by_cases reach : Reach N.real p.1 p.2
  swap
  · refine le_trans (by norm_num : (1:ℝ)/49 ≤ 1) (Law.surely _ _ ?_).symm.le
    exact fun _ hr => (reach hr).elim
  obtain ⟨cnt,hit⟩ := long_spec hq reach ready
  have s := sufficient hn (cnt.trans (show 3*q*#(targets N q p) ≤ 6*q*#(targets N q p) by
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))))
  apply le_trans (by norm_num : (1:ℝ)/49 ≤ 1/7) ((good_hit _ s).trans ?_)
  exact Law.prob_mono _ (fun R h => (hit R h).mono subset_union_right le_rfl)

end WA.Exec.Pair
