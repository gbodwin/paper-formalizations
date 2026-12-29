import Weak.Duration
noncomputable section
namespace Directed.Grid
open Finset Adaptive Maker
open scoped Classical
attribute [local instance] eqNodes
variable {L : ℕ} [NeZero L]

/-- Extend both sampled levels to legal completed runs. The score remembers
the first two demand choices and whether the second level was low enough. -/
theorem extension (h : 32 ≤ L) (t : Trial (pairs L) opt (dist arc opt))
    (u : Trial (rest L) opt (dist arc opt)) :
    let ρ := logTwo (n L)
    ∃ (q : t.law.I → Law (Finset (Node L))) (score : ∀ i, (q i).I → ℝ),
      Original arc L ρ (t.law.bind q) ∧
      (∀ i, Run arc ρ (tail (pairs L) (t.law.out i)) (next (t.law.out i)) opt (4*(1/L)) (q i)) ∧
      (∀ i j, score i j = 0 ∨
        (score i j = 1 ∧ (t.law.out i).1 = idle L ∧
          Same arc ρ opt (4*(1/L)) (rest L) univ (rest L).card ((q i).out j))) ∧
      1 ≤ (n L:ℝ)^5 * ∑ i, ∑ j, (t.law.bind q).wt ⟨i,j⟩ * score i j := by
  intro ρ
  have pos := NeZero.pos L
  obtain ⟨a,b⟩ := logs h
  have p : 0 < ρ := zero_lt_one.trans_le a
  obtain ⟨k,d,s⟩ := remains (L:=L)
  have m := optimal (Subset.refl (pairs L))
  have branch (i : t.law.I) :
      ∃ (r : Law (Finset (Node L))) (f : r.I → ℝ),
        Run arc ρ (tail (pairs L) (t.law.out i)) (next (t.law.out i)) opt (4*(1/L)) r ∧
        (∀ j, f j = 0 ∨ (f j = 1 ∧ (t.law.out i).1 = idle L ∧
          Same arc ρ opt (4*(1/L)) (rest L) univ (rest L).card (r.out j))) ∧
        (∑ j, r.wt j * f j) =
          u.law.mean (fun y => if failure (t.law.out i,y) then 1 else 0) := by
    by_cases hi : (t.law.out i).1 = idle L
    · obtain ⟨hp,hu⟩ := nextIdle hi
      rw [hp,hu]
      have val (j : u.law.I) : OK arc (tail (rest L) (u.law.out j)) (next (u.law.out j)) opt (4*(1/L)) :=
        (optimal s).valid.shrink (erase_subset ..) sdiff_subset
      choose r hr using fun j => run_exists ρ (val j) (by positivity)
      refine ⟨u.law.bind r,fun j => if trigger (u.law.out j.1) then 1 else 0,
        .draw (stay a) u r hr,?_,?_⟩
      · intro j
        dsimp only
        split
        next yes =>
          have e : (rest L).card = (tail (rest L) (u.law.out j.1)).card+1 := by
            rw [tail,card_erase_of_mem (u.drawn j.1).1]
            have := card_pos.mpr u.live
            omega
          right
          refine ⟨rfl,hi,?_⟩
          rw [e]
          exact .more (stay a) u j.1 (allStay (hr j.1) (val j.1) p (collapse yes) j.2)
        exact .inl rfl
      change (∑ j : Σ i, (r i).I, u.law.wt j.1*(r j.1).wt j.2 *
        (if trigger (u.law.out j.1) then 1 else 0)) = _
      rw [Fintype.sum_sigma]
      simp [← mul_sum,Law.total,Law.mean,failure,hi]
    have v : OK arc (tail (pairs L) (t.law.out i)) (next (t.law.out i)) opt (4*(1/L)) :=
      m.valid.shrink (erase_subset ..) sdiff_subset
    obtain ⟨r,hr⟩ := run_exists ρ v (by positivity)
    exact ⟨r,fun _ => 0,hr,fun _ => .inl rfl,by simp [failure,hi]⟩
  choose q score run mark e using branch
  refine ⟨q,score,.draw (.adopt m (switch hmem p b)) t q run,run,mark,?_⟩
  have eq : (∑ i, ∑ j, (t.law.bind q).wt ⟨i,j⟩ * score i j) = two t u := by
    apply sum_congr rfl
    intro i _
    change (∑ j, t.law.wt i * (q i).wt j * score i j) = _
    rw [show _ = _ from congrArg (fun z => t.law.wt i * z) (e i).symm]
    simp only [mul_sum,mul_assoc]
  rw [eq,joint]
  exact prob_gap h _ _ (firstOdds t) (odds k u)
end Directed.Grid
