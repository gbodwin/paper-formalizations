import OnlineReachabilityPreservers.TangleMean

/-! Erase one specified incidence per realized forest. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Tangle
open Finset SharedBins Raffle
variable {V I Ω T : Type*} [DecidableEq V] [Fintype V] [Fintype Ω] [Nonempty Ω]
  {q u : I → ℕ} {c : ∀ i, Ω → Fin (q i)} {D : ℕ}

omit [Fintype V] [DecidableEq V] [Fintype Ω] [Nonempty Ω] in
theorem indicator (es : List (Step I V)) (f : V → Ω) :
    (if event c es f = 1 then 1 else 0) = event c es f := by
  induction es with
  | nil => simp [event]
  | cons e es ih =>
    obtain ⟨i,x,y⟩ := e
    rw [event]
    split
    · exact ih
    · simp

variable [Fintype T] [Fintype I] (F : T → List (Step I V))
theorem clipped (X : I → Finset V) (ok : Balanced c u) (forest : ∀ t, Forest (F t)) (big : 30 ≤ D) :
    ∃ (f : V → Ω) (Y : I → Finset V), (∀ i, Y i ⊆ X i) ∧
      (∀ i b, load (Y i) (c i ∘ f) b ≤ D) ∧
      9*Fintype.card (V → Ω)*(∑ i, min (q i*D) (X i).card) + 10*Fintype.card (V → Ω)*(∑ t, event c (F t) f) ≤
        10*Fintype.card (V → Ω)*(∑ i, (Y i).card) + 10*cost F q (Fintype.card (V → Ω)) := by
  choose B sub cnt using fun i => exists_subset_card_eq (s := X i) (min_le_right (q i*D) _)
  obtain ⟨f,cost⟩ := mean F ok forest B big (fun i => by rw [cnt]; exact min_le_left ..)
  choose Y part cap size using fun i => clip (B i) (c i ∘ f) D
  refine ⟨f,Y,fun i => (part i).trans (sub i),cap,?_⟩
  have totalY := sum_congr (s₁ := univ) rfl fun i _ => size i
  rw [sum_add_distrib] at totalY
  simp only [cnt] at totalY cost
  nlinarith only [cost,congrArg (Fintype.card (V → Ω) * ·) totalY]

variable [DecidableEq I] (j : T → I) (x : T → V)

theorem quota (X : I → Finset V) (ok : Balanced c u) (forest : ∀ t, Forest (F t)) (big : 30 ≤ D) :
    ∃ (f : V → Ω) (Z : I → Finset V), (∀ i, Z i ⊆ X i) ∧
      (∀ i b, load (Z i) (c i ∘ f) b ≤ D) ∧
      (∀ t, x t ∈ Z (j t) → event c (F t) f ≠ 1) ∧
      9*Fintype.card (V → Ω)*(∑ i, min (q i*D) (X i).card) ≤
        10*Fintype.card (V → Ω)*(∑ i, (Z i).card) + 10*cost F q (Fintype.card (V → Ω)) := by
  obtain ⟨f,Y,part,cap,pay⟩ := clipped F X ok forest big
  let S := univ.filter fun t => event c (F t) f = 1
  let A i := S.filter fun t => j t = i
  let Z i := Y i \ (A i).image x
  have sub i : Z i ⊆ Y i := sdiff_subset
  refine ⟨f,Z,fun i => (sub i).trans (part i),?_,?_,?_⟩
  · intro i b
    exact (card_le_card (filter_subset_filter _ (sub i))).trans (cap i b)
  · intro t kept hit
    exact (mem_sdiff.mp kept).2 (mem_image.mpr
      ⟨t,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hit⟩,rfl⟩,rfl⟩)
  have total : ∑ i, (A i).card = ∑ t, event c (F t) f := by
    conv_rhs => arg 2; ext t; rw [← indicator (F t) f]
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    exact (card_eq_sum_card_fiberwise (s := S) (t := univ) (f := j) (fun _ _ => mem_univ _)).symm
  have delta (i) : (Y i).card ≤ (Z i).card + (A i).card := by
    have bound := card_le_card (show Y i ⊆ Z i ∪ (A i).image x by
      intro a ha
      by_cases m : a ∈ (A i).image x
      · exact mem_union_right _ m
      exact mem_union_left _ (mem_sdiff.mpr ⟨ha,m⟩))
    exact bound.trans (card_union_le .. |>.trans (Nat.add_le_add_left card_image_le _))
  have loss := sum_le_sum (s := univ) fun i _ => delta i
  rw [sum_add_distrib,total] at loss
  have scaled := Nat.mul_le_mul_left (10*Fintype.card (V → Ω)) loss
  rw [mul_add] at scaled
  omega

end OnlineReachabilityPreservers.Tangle
