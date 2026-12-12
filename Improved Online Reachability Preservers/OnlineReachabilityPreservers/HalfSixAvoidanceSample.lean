import OnlineReachabilityPreservers.FullSevenForcedErasure

/-! A finite averaging bound for avoiding large incidence sets. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.IncidenceSample
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ}

theorem fiber (pos : 0 < r) (s : Finset α) :
    r^s.card * (∑ f : α → Fin r, if ∀ x ∈ s, f x = ⟨0,pos⟩ then 1 else 0 : ℕ) =
      Fintype.card (α → Fin r) := by
  let g (x : α) : Finset (Fin r) := if x ∈ s then {⟨0,pos⟩} else univ
  have eq : (univ.filter fun f : α → Fin r => ∀ x ∈ s, f x = ⟨0,pos⟩) =
      Fintype.piFinset g := by
    ext f
    simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset]
    constructor
    · intro h i
      by_cases hi : i ∈ s <;> simp [g,hi,h]
    intro h i hi
    simpa [g,hi] using h i
  have h : (∏ x, (g x).card) * r^s.card = ∏ _x : α, r := by
    have extra : r^s.card = ∏ x : α, if x ∈ s then r else 1 := by
      rw [← prod_filter]
      simp
    rw [extra,← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ s <;> simp [g,hi]
  rw [← sum_filter,eq,sum_const,smul_eq_mul,mul_one,Fintype.card_piFinset,mul_comm,h]
  simp

theorem average (U : Finset α) (E : Finset (Finset α)) (pos : 0 < r) {d : ℕ}
    (large : ∀ e ∈ E, d+1 ≤ e.card) (few : 2*E.card ≤ r^d*U.card) :
    ∃ S : Finset α, S ⊆ U ∧ U.card + 2*r*(E.filter (· ⊆ S)).card ≤ 2*r*S.card := by
  let N := Fintype.card (α → Fin r)
  let S (f : α → Fin r) := U.filter fun x => f x = ⟨0,pos⟩
  let B (f : α → Fin r) := E.filter fun e => ∀ x ∈ e, f x = ⟨0,pos⟩
  have pay : r*(∑ f, (S f).card) = U.card*N := by
    simp only [S,card_eq_sum_ones,sum_filter]
    rw [sum_comm,mul_sum]
    calc
      _ = ∑ _x ∈ U, N := sum_congr rfl fun x _ => by simpa [N] using fiber pos {x}
      _ = _ := by simp
  have loss : r^(d+1)*(∑ f, (B f).card) ≤ E.card*N := by
    simp only [B,card_eq_sum_ones,sum_filter]
    rw [sum_comm,mul_sum]
    calc
      _ ≤ ∑ _e ∈ E, N := sum_le_sum fun e he =>
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right pos (large e he))).trans_eq (fiber pos e)
      _ = _ := by simp
  have cost : 2*r*(∑ f, (B f).card) ≤ U.card*N := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos pos d)
    rw [pow_succ] at loss
    nlinarith only [loss,Nat.mul_le_mul_right N few]
  let _ : Nonempty (Fin r) := ⟨⟨0,pos⟩⟩
  by_contra! bad
  have lt (f : α → Fin r) : 2*r*(S f).card < U.card + 2*r*(B f).card := by
    refine (bad (S f) (filter_subset ..)).trans_le (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (card_le_card ?_)) _)
    intro e h
    obtain ⟨he,sub⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨he,fun x hx => (mem_filter.mp (sub hx)).2⟩
  have h := sum_lt_sum_of_nonempty (univ_nonempty (α := α → Fin r)) fun f _ => lt f
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_const,card_univ,smul_eq_mul] at h
  change _ < N*U.card + _ at h
  linarith only [pay,cost,h]

/-- Keep a random color class and erase one witness from each
forbidden set contained in that class. -/
theorem avoid (U : Finset α) (E : Finset (Finset α)) (pos : 0 < r) {d : ℕ}
    (large : ∀ e ∈ E, d+1 ≤ e.card) (few : 2*E.card ≤ r^d*U.card) :
    ∃ D : Finset α, U.card + 2*r*(U ∩ D).card ≤ 2*r*U.card ∧
      ∀ e ∈ E, ∃ x ∈ e, x ∈ D := by
  obtain ⟨S,sub,pay⟩ := average U E pos large few
  let B := E.filter (· ⊆ S)
  have hit (e : B) : e.val.Nonempty :=
    card_pos.mp (lt_of_lt_of_le (Nat.succ_pos _) (large _ (mem_filter.mp e.property).1))
  choose pick on using hit
  let L := univ.image pick
  have bound : L.card ≤ B.card := card_image_le.trans (by simp)
  let K := S \ L
  have keep : U.card ≤ 2*r*K.card := by
    have split : S.card ≤ K.card + B.card :=
      (card_le_card (show S ⊆ K ∪ L from fun x hx => by
        by_cases h : x ∈ L
        · exact mem_union_right _ h
        exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩))).trans
        ((card_union_le ..).trans (Nat.add_le_add_left bound _))
    change U.card + 2*r*B.card ≤ _ at pay
    nlinarith only [pay,Nat.mul_le_mul_left (2*r) split]
  refine ⟨Kᶜ,?_,?_⟩
  · have h : (U ∩ Kᶜ).card + K.card = U.card := by
      rw [← sdiff_eq_inter_compl]
      exact card_sdiff_add_card_eq_card ((sdiff_subset ..).trans sub)
    nlinarith only [keep,congrArg (2*r*·) h]
  intro e he
  by_cases part : e ⊆ S
  · let t : B := ⟨e,mem_filter.mpr ⟨he,part⟩⟩
    exact ⟨pick t,on t,mem_compl.mpr fun h =>
      (mem_sdiff.mp h).2 (mem_image_of_mem pick (mem_univ t))⟩
  obtain ⟨x,hx,no⟩ := not_subset.mp part
  exact ⟨x,hx,mem_compl.mpr fun h => no (mem_sdiff.mp h).1⟩

end OnlineReachabilityPreservers.IncidenceSample
