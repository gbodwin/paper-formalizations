import OnlineReachabilityPreservers.RiverRepeat
import OnlineReachabilityPreservers.DetourLayer

/-! Select one side of the crossing dichotomy for the entire family. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.River
open Finset
variable {n p : ℕ}

theorem select (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (hn : 0 < n) (hp : 0 < p) (W : ℕ) :
    ∃ T, (∀ i, T i ⊆ (rows i).toFinset) ∧
      (∑ i, (rows i).length) ≤ 13 * ∑ i, (T i).card ∧
      ((∀ i, ∀ x ∈ T i, ¬ Crossing rows W i x) ∨ Reserve rows W T) := by
  classical
  let A (i) := (rows i).toFinset.filter fun x => ¬ Crossing rows W i x
  let F (i) := (rows i).toFinset.filter fun x => Crossing rows W i x
  have tally : (∑ i, (rows i).length) = (∑ i, (F i).card) + ∑ i, (A i).card := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [← List.toFinset_card_of_nodup (ss i)]
    exact (card_filter_add_card_filter_not ..).symm
  by_cases big : (∑ i, (rows i).length) ≤ 13 * ∑ i, (A i).card
  · exact ⟨A,fun _ => filter_subset ..,big,.inl fun _ _ h => (mem_filter.mp h).2⟩
  let far (i) := (rows i).filter fun x => decide (x ∈ F i)
  have mem (i x) : x ∈ far i ↔ x ∈ F i := by
    simp only [far,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨List.mem_toFinset.mp (mem_filter.mp h).1,h⟩⟩
  have nd (i) : (far i).Nodup := List.filter_sublist.nodup (ss i)
  have count : (∑ i, (far i).length) = ∑ i, (F i).card := by
    apply sum_congr rfl
    intro i _
    rw [← List.toFinset_card_of_nodup (nd i)]
    exact congrArg Finset.card (Finset.ext fun x => List.mem_toFinset.trans (mem i x))
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let _ : Nonempty (Fin p) := ⟨⟨0,hp⟩⟩
  have existsRet (i x) (hit : x ∈ far i) : Crossing rows W i x :=
    (mem_filter.mp ((mem i x).mp hit)).2
  unfold Crossing at existsRet
  choose! y B C D spec using existsRet
  let bad (a : Fin p × Fin n) : Finset (Fin p) :=
    {B a.1 a.2,C a.1 a.2,D a.1 a.2} \ {a.1}
  have off (a) : a.1 ∉ bad a := by simp [bad]
  have size (a) : (bad a).card ≤ 3 :=
    (card_le_card sdiff_subset).trans ((card_insert_le ..).trans
      (Nat.succ_le_succ ((card_insert_le ..).trans (by simp))))
  obtain ⟨kept,sub,mass,cut⟩ := Detour.cut_incidence Prod.fst nd (by decide : 0 < 3) bad off size
  have simple (i) := (sub i).nodup (nd i)
  refine ⟨fun i => (kept i).toFinset,fun i x h => ?_,?_,.inr ?_⟩
  · exact (mem_filter.mp ((mem i x).mp ((sub i).subset (List.mem_toFinset.mp h)))).1
  · simp only [List.toFinset_card_of_nodup (simple _)]
    omega
  intro i x hx P on ne
  obtain ⟨s,hs⟩ := on
  have h := List.mem_toFinset.mp hx
  obtain ⟨ret,lt⟩ := spec i x ((sub i).subset h)
  have avoid := cut i x h P s (List.mem_toFinset.mp hs)
  simp only [bad,mem_sdiff,mem_insert,mem_singleton,ne,not_false_eq_true,and_true,not_or] at avoid
  exact ⟨_,_,_,_,ret,lt,Ne.symm avoid.1,Ne.symm avoid.2.1,Ne.symm avoid.2.2⟩

end OnlineReachabilityPreservers.River
