import Directed.MakeIntervals
namespace Directed.Maker
open Finset Fair Adaptive Witness
variable {V : Type} [Fintype V] [LinearOrder V] {G : V → V → Prop} [DecidableRel G]
    {U : Finset V} {u f : V → ℚ} {a b : V}

theorem metric_cast (hu : ∀ x, 0 ≤ lift u x) (G : V → V → Prop) [DecidableRel G] (a b : V) :
    Program.metric G (lift u) a b = ((Program.metric G u a b : ℚ) : ℝ) := by
  have h : ∀ x, 0 ≤ u x := fun i => (Rat.cast_nonneg (K:=ℝ)).mp (hu i)
  apply le_antisymm
  · rcases Program.metric_spec G h a b with e|⟨S,hs,e⟩
    · rw [e,Rat.cast_one]
      unfold Program.metric; split; exact le_rfl; exact min_le_left _ _
    rw [e,cast_sum]
    exact Program.metric_le hu hs
  · rcases Program.metric_spec G hu a b with e|⟨S,hs,e⟩
    · rw [e]; norm_cast
      unfold Program.metric; split; exact le_rfl; exact min_le_left _ _
    rw [e]
    have t := (Rat.cast_le (K:=ℝ)).mpr (Program.metric_le h hs)
    rw [cast_sum] at t
    exact t

def points (u f : V → ℚ) :=
  (univ.image f ∪ univ.image (fun x => f x+u x)).filter fun t => 0 < t ∧ t < 1

def sampler (u f : V → ℚ) := divide 0 ((points u f).sort (· ≤ ·))

omit [LinearOrder V] in
theorem sampler_spec (U : Finset V) (h : ∀ x, lift f x ≤ 1)
    (c : Levels (lift u) (lift f)) (ct : ContinuousLevel c) :
    (sampler u f).ok ∧ (sampler u f).depth ≤ 2*Fintype.card V ∧
    ∀ F : Finset V → ℝ, (sampler u f).val (fun t => F (hit U u f t)) =
      c.law.mean (fun t => F (hit U (lift u) (lift f) t)) := by
  let S := points u f
  have hl (x) (hx : x ∈ S.sort (· ≤ ·)) := (mem_filter.mp ((mem_sort _).mp hx : x ∈ S)).2
  obtain ⟨ok,d,i⟩ := divide_spec 0 (S.sort (· ≤ ·)) zero_lt_one
    (List.pairwise_cons.mpr ⟨fun x hx => (hl x hx).1,S.sortedLT_sort.pairwise⟩)
    (fun x hx => (hl x hx).2)
  refine ⟨ok,d.trans ?_,?_⟩
  · rw [length_sort]
    exact (card_filter_le ..).trans ((card_union_le ..).trans
      ((add_le_add card_image_le card_image_le).trans_eq (by rw [card_univ,two_mul])))
  intro F
  have e := ct U (lift f) (fun x => (min_eq_right (h x)).symm) F
  have k : ∀ (t : ℚ) (z : ℝ), 0 ≤ t → (t:ℝ) < z → z < 1 →
      (∀ b ∈ S.sort (· ≤ ·), b ≤ t ∨ z < (b:ℝ)) →
      F (hit U u f t) = F (closed U (lift u) (lift f) z) := by
    intro t z ht tz z1 hx
    have both (q : ℚ) (hq : q ∈ univ.image f ∪ univ.image (fun x => f x+u x)) :
        (q:ℝ) ≤ t ∨ z < (q:ℝ) := by
      rcases le_or_gt q 0 with lo|lo
      · exact Or.inl (Rat.cast_le.mpr (lo.trans ht))
      rcases lt_or_ge q 1 with hi|hi
      · exact (hx q ((mem_sort _).mpr (mem_filter.mpr ⟨hq,lo,hi⟩))).imp_left Rat.cast_le.mpr
      exact Or.inr (z1.trans_le (by exact_mod_cast hi))
    apply congrArg F
    have eq : hit U u f t = hit U (lift u) (lift f) (t:ℝ) := by
      ext x; simp only [hit,mem_filter,lift,← Rat.cast_add,Rat.cast_lt,Rat.cast_le]
    rw [eq]
    apply identical U _ (fun x => (min_eq_right (h x)).symm) tz z1
    · exact fun x => both _ (mem_union_left _ (mem_image_of_mem f (mem_univ x)))
    intro x
    have v := both _ (mem_union_right _ (mem_image_of_mem (fun y => f y+u y) (mem_univ x)))
    rw [Rat.cast_add] at v
    exact v.imp (fun a => (min_le_right _ _).trans a) (fun a => lt_min z1 a)
  have m := i (fun t => F (hit U u f t)) (fun z => F (closed U (lift u) (lift f) z)) k
  rw [Rat.cast_zero,sub_zero,one_mul] at m
  exact m.unique e
end Directed.Maker
