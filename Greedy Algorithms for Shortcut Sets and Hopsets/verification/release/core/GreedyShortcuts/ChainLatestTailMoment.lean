import GreedyShortcuts.ChainLatestTail
import GreedyShortcuts.ChainUnsaturatedMoment
import Mathlib.Algebra.Order.Chebyshev

/-! The actual raw comparison can average over one covered tail per
source-chain and head group. This does not restrict the selected edge. -/

namespace GreedyShortcuts.ChainDistance.Context

open Finset DirectedPaths ChainFirst CanonicalSegments
open LinearDistancePreservers.ConsistentTiebreaking

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable (T : ChainDistance.Context V I)

/-- The current unsaturated covered choices whose tail is latest on its
chain among vertices that reach the head. -/
noncomputable def latestTailChoices (H : Finset (V × V)) : Finset (V × V) := by
  classical
  exact (T.unsaturated H).filter (fun e => label T.chains e.1 ≠ none ∧
    ∀ w, label T.chains w = label T.chains e.1 → Reachable T.G w e.2 → Reachable T.G w e.1)

theorem latestTailChoices_antitone : Antitone T.latestTailChoices := by
  classical
  intro H J hHJ
  exact Finset.filter_subset_filter _ (T.unsaturated_antitone hHJ)

theorem latestTailChoices_legal (H : Finset (V × V)) :
    T.latestTailChoices H ⊆ candidates T.G := by
  classical
  exact (Finset.filter_subset _ _).trans (T.unsaturated_legal H)

theorem latestTailChoices_card_le_unsaturated (H : Finset (V × V)) :
    (T.latestTailChoices H).card ≤ (T.unsaturated H).card := by
  classical
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- Physical edges in the new comparison set have different group keys. -/
theorem latestTailChoices_group_injective (H : Finset (V × V)) :
    Set.InjOn (fun e : V × V => (label T.chains e.1,e.2)) (T.latestTailChoices H : Set (V × V)) := by
  classical
  intro e he f hf heq
  have hhead := congrArg Prod.snd heq
  have hlabel := congrArg Prod.fst heq
  have hef := (Finset.mem_filter.mp hf).2.2 e.1 hlabel
    (hhead ▸ ((mem_candidates T.G _).mp (T.latestTailChoices_legal H he)).2)
  have hfe := (Finset.mem_filter.mp he).2.2 f.1 hlabel.symm
    (hhead.symm ▸ ((mem_candidates T.G _).mp (T.latestTailChoices_legal H hf)).2)
  exact Prod.ext ((acyclic_iff_reachable_antisymm T.G).mp T.acyclic _ _ hef hfe) hhead

/-- Moving the tail to the latest reachable position on the same covered
chain preserves the head and dominates the old comparison. -/
theorem exists_latest_covered_tail {u v : V} {c : I}
    (hu : label T.chains u = some c) (huv : Reachable T.G u v) :
    ∃ z, label T.chains z = some c ∧ Reachable T.G u z ∧ Reachable T.G z v ∧
      ∀ w, label T.chains w = some c → Reachable T.G w v → Reachable T.G w z := by
  classical
  let C := T.chains c
  let live := (Finset.univ : Finset (Fin C.length)).filter (fun j => Reachable T.G (C.node j) v)
  have order {i j : Fin C.length} (h : i ≤ j) : Reachable T.G (C.node i) (C.node j) := by
    rcases lt_or_eq_of_le h with hlt | rfl
    · exact C.forward _ _ hlt
    · exact reachable_refl _ _
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (mem_of_label T.chains hu)
  have hiLive : i ∈ live := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi.symm ▸ huv⟩
  let j := live.max' ⟨i,hiLive⟩
  have hj : j ∈ live := Finset.max'_mem _ _
  refine ⟨C.node j,label_node T.chains T.disjoint c j,?_,(Finset.mem_filter.mp hj).2,?_⟩
  · rw [← hi]
    exact order (Finset.le_max' _ _ hiLive)
  · intro w hw hwv
    obtain ⟨l,_,hl⟩ := Finset.mem_image.mp (mem_of_label T.chains hw)
    have hl' : l ∈ live := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl.symm ▸ hwv⟩
    rw [← hl]
    exact order (Finset.le_max' _ _ hl')

/-- An actually profitable comparison from a covered chain has a
canonical replacement that dominates its gain on the given demand. -/
theorem latest_covered_tail_comparison {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s t u v : V} (hst : (s,t) ∈ T.important) (he : (u,v) ∈ T.unsaturated H)
    (hu : label T.chains u ≠ none)
    (hgain : T.distance (insert (u,v) H) s t < T.distance H s t) :
    ∃ z, (z,v) ∈ T.latestTailChoices H ∧ label T.chains z = label T.chains u ∧
      T.distance (insert (z,v) H) s t ≤ T.distance (insert (u,v) H) s t := by
  classical
  have huv := (mem_candidates T.G _).mp (T.unsaturated_legal H he)
  obtain ⟨c,hc⟩ := Option.ne_none_iff_exists'.mp hu
  obtain ⟨z,hzc,huz,hzv,hlatest⟩ := T.exists_latest_covered_tail hc huv.2
  have hz : (z,v) ∈ candidates T.G := by
    apply (mem_candidates T.G _).mpr
    refine ⟨?_,hzv⟩
    intro heq
    change z = v at heq
    subst z
    exact (Nat.ne_of_lt (Finset.mem_filter.mp he).2)
      (T.same_chain_saturated H huv.2 hc hzc).symm
  have hd := T.later_tail_distance_le hH (T.unsaturated_legal H he) hz huz (hc.trans hzc.symm)
    (T.same_chain_saturated H huz hc hzc) s t
  have hpositive : T.potential (insert (z,v) H) < T.potential H := by
    have hsum := Finset.single_le_sum (s := T.important)
      (f := fun st => T.distance H st.1 st.2 - T.distance (insert (z,v) H) st.1 st.2)
      (fun _ _ => Nat.zero_le _) hst
    rw [← T.potential_drop_sum] at hsum
    change T.distance H s t - T.distance (insert (z,v) H) s t ≤
      T.potential H - T.potential (insert (z,v) H) at hsum
    omega
  have hv := Option.ne_none_iff_exists'.mpr
    (T.important_covered (Finset.mem_filter.mp he).1)
  refine ⟨z,Finset.mem_filter.mpr ⟨T.positive_covered_choice hH hz hv hpositive,?_,?_⟩,
    hzc.trans hc.symm,hd⟩
  · simp [hzc]
  · intro w hw hwv
    exact hlatest w (hw.trans hzc) hwv

/-- Distinct tail labels preserve all k² comparisons after moving the
tails. Each comparison is still for the original source and target. -/
theorem pair_latestTail_cubic_charge {H : Finset (V × V)}
    (hH : H ⊆ candidates T.G) {s t : V} (hst : (s,t) ∈ T.important) :
    (T.distance H s t - 3)^3 ≤ 32 * ∑ e ∈ T.latestTailChoices H,
      (T.distance H s t - T.distance (insert e H) s t) := by
  classical
  let L := T.distance H s t
  by_cases hs : L < 4
  · have hz : T.distance H s t - 3 = 0 := by dsimp [L] at hs; omega
    simp [hz]
  · let k := L/4
    have hk : 0 < k := by dsimp [k]; omega
    have hL : 4*k ≤ T.distance H s t := by change 4*(L/4)≤L; omega
    obtain ⟨sources,targets,hsc,htc,hcovered,hinj,h⟩ :=
      T.many_covered_label_shortcut_choices hH hst k hk hL
    let choices := sources ×ˢ targets
    have move (e : choices) :
        ∃ z, (z,e.val.2) ∈ T.latestTailChoices H ∧ label T.chains z = label T.chains e.val.1 ∧
          2*k ≤ T.distance H s t - T.distance (insert (z,e.val.2) H) s t := by
      obtain ⟨hu,hv⟩ := Finset.mem_product.mp e.property
      obtain ⟨_,he,hd⟩ := h _ hu _ hv
      have hlt : T.distance (insert e.val H) s t < T.distance H s t := by
        rcases e with ⟨⟨u,v⟩,_⟩
        dsimp only at hu hv hd ⊢
        omega
      obtain ⟨z,hz,hl,hzdist⟩ := T.latest_covered_tail_comparison hH hst he
        (hcovered _ hu) hlt
      refine ⟨z,hz,hl,?_⟩
      rcases e with ⟨⟨u,v⟩,_⟩
      dsimp only at hd hzdist ⊢
      omega
    choose latest hlatest using move
    let f : choices → V × V := fun e => (latest e,e.val.2)
    have hf : Function.Injective f := by
      intro e e' heq
      apply Subtype.ext
      have htail : latest e = latest e' := congrArg (fun e : V × V => e.1) heq
      have hlabel : label T.chains e.val.1 = label T.chains e'.val.1 :=
        (hlatest e).2.1.symm.trans (htail ▸ (hlatest e').2.1)
      have hhead := congrArg (fun st : V × V => st.2) heq
      change e.val.2 = e'.val.2 at hhead
      exact Prod.ext (hinj (Finset.mem_product.mp e.property).1 (Finset.mem_product.mp e'.property).1 hlabel)
        hhead
    let actual := Finset.univ.image f
    have hsize : actual.card = k*k := by
      simp only [actual,Finset.card_image_of_injective _ hf,Finset.card_univ,Fintype.card_coe,
        choices,Finset.card_product,hsc,htc]
    have hsmall : actual ⊆ T.latestTailChoices H := by
      intro e he
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp he
      exact (hlatest z).1
    have hsaving : 2*k^3 ≤ ∑ e ∈ T.latestTailChoices H,
        (T.distance H s t - T.distance (insert e H) s t) := by
      calc
        _ = ∑ _ ∈ actual, 2*k := by simp [hsize]; ring
        _ ≤ ∑ e ∈ actual, (T.distance H s t - T.distance (insert e H) s t) := by
          apply Finset.sum_le_sum
          intro e he
          obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp he
          exact (hlatest z).2.2
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsmall (fun _ _ _ => Nat.zero_le _)
    have htail : L-3 ≤ 4*k := by dsimp [k]; omega
    change (L-3)^3 ≤ _
    nlinarith [Nat.pow_le_pow_left htail 3]

/-- Averaging the long-distance moment over the latest covered tails
does not restrict the greedy edge and also bounds dark moves. -/
theorem latestTail_cubic_moment {H : Finset (V × V)} (hH : H ⊆ candidates T.G) (M : ℕ)
    (hcap : ∀ e ∈ candidates T.G, T.potential H - T.potential (insert e H) ≤ M) :
    (∑ st ∈ T.important, (T.distance H st.1 st.2-3)^3) ≤ 32*(T.latestTailChoices H).card*M := by
  classical
  calc
    _ ≤ ∑ st ∈ T.important, 32*∑ e ∈ T.latestTailChoices H,
        (T.distance H st.1 st.2 - T.distance (insert e H) st.1 st.2) :=
      Finset.sum_le_sum (fun _ hst => T.pair_latestTail_cubic_charge hH hst)
    _ = 32 * ∑ e ∈ T.latestTailChoices H, (T.potential H - T.potential (insert e H)) := by
      rw [← Finset.mul_sum,Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro e _
      exact (T.potential_drop_sum H e).symm
    _ ≤ 32 * ∑ _ ∈ T.latestTailChoices H, M :=
      Nat.mul_le_mul_left _ (Finset.sum_le_sum (fun e he => hcap e (T.latestTailChoices_legal H he)))
    _ = _ := by simp [Nat.mul_assoc]

/-- The endpoint excess above three units per unsaturated demand pays
from the cubic moment, with the reduced number of comparison groups. -/
theorem latestTail_shifted_excess_cubed {H : Finset (V × V)} (hH : H ⊆ candidates T.G) (M : ℕ)
    (hcap : ∀ e ∈ candidates T.G, T.potential H - T.potential (insert e H) ≤ M) :
    (T.excessPotential H - 3*(T.unsaturated H).card)^3 ≤
      32*(T.latestTailChoices H).card*(T.unsaturated H).card^2*M := by
  classical
  let U := T.unsaturated H
  let gap := fun st : V × V => T.distance H st.1 st.2 - 3
  have hE : T.excessPotential H ≤ 3*U.card + ∑ st ∈ U, gap st := by
    rw [T.excess_eq_sum_unsaturated]
    calc
      _ ≤ ∑ st ∈ U, (3 + gap st) :=
        Finset.sum_le_sum (fun st _ => by dsimp only [gap]; omega)
      _ = _ := by simp [Finset.sum_add_distrib,Nat.mul_comm]
  have hcut : T.excessPotential H - 3*U.card ≤ ∑ st ∈ U, gap st := by omega
  have hJ := pow_sum_le_card_mul_sum_pow (s := U) (f := gap) (fun _ _ => Nat.zero_le _) 2
  change (∑ st ∈ U, gap st)^3 ≤ U.card^2 * ∑ st ∈ U, (gap st)^3 at hJ
  have hsub : U ⊆ T.important := Finset.filter_subset _ _
  have hM : ∑ st ∈ U, (gap st)^3 ≤ 32*(T.latestTailChoices H).card*M :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)).trans
      (T.latestTail_cubic_moment hH M hcap)
  calc
    _ ≤ (∑ st ∈ U, gap st)^3 := Nat.pow_le_pow_left hcut 3
    _ ≤ _ := hJ.trans ((Nat.mul_le_mul_left _ hM).trans_eq (by dsimp only [U]; ring))

end GreedyShortcuts.ChainDistance.Context
