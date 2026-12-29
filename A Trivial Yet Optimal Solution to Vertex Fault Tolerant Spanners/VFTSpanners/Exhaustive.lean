import VFTSpanners.Runtime

namespace VFTSpanners
open SimpleGraph Finset
variable {α : Type*} [DecidableEq α]

/-- Executable eager schedule. Construct each allowed size class directly. -/
def faultList (l : List α) (f : ℕ) : List (Finset α) :=
  (List.range (l.length+1)).flatMap fun j =>
    if j ≤ f then (l.sublistsLen j).map List.toFinset else []

theorem faultList_spec (l : List α) (hl : l.Nodup) (f : ℕ) (F : Finset α) :
    F ∈ faultList l f ↔ F ∈ admissibleFaultSets l.toFinset f := by
  rw [mem_admissibleFaultSets, faultList, List.mem_flatMap]
  constructor
  · rintro ⟨j,_,h⟩
    split_ifs at h with hj
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
      obtain ⟨hsub,rfl⟩ := List.mem_sublistsLen.mp hs
      refine ⟨?_,by rwa [List.toFinset_card_of_nodup (hl.sublist hsub)]⟩
      intro a ha
      exact List.mem_toFinset.mpr (hsub.subset (List.mem_toFinset.mp ha))
    · simp at h
  · rintro ⟨hs,hf⟩
    let s := l.filter (fun a => decide (a ∈ F))
    have hsub : s.Sublist l := List.filter_sublist
    have he : s.toFinset = F := by
      ext a
      simp [s]
      exact fun h => List.mem_toFinset.mp (hs h)
    have hlen := List.toFinset_card_of_nodup (hl.sublist hsub)
    rw [he] at hlen
    refine ⟨F.card,List.mem_range.mpr (by have := hsub.length_le; omega),?_⟩
    simp only [hf, ↓reduceIte]
    exact List.mem_map.mpr ⟨s,List.mem_sublistsLen.mpr ⟨hsub,hlen.symm⟩,he⟩

theorem faultList_length (l : List α) (hl : l.Nodup) (f : ℕ) :
    (faultList l f).length = (admissibleFaultSets l.toFinset f).card := by
  rw [admissibleFaultSets_card, List.toFinset_card_of_nodup hl, faultList,
    List.length_flatMap, ← List.sum_toFinset _ List.nodup_range]
  have hr : (List.range (l.length+1)).toFinset = range (l.length+1) := by ext; simp
  rw [hr]
  apply sum_congr rfl
  intro i _
  split_ifs <;> simp [List.length_sublistsLen]

theorem faultList_nodup (l : List α) (hl : l.Nodup) (f : ℕ) :
    (faultList l f).Nodup := by
  have ht : (faultList l f).toFinset = admissibleFaultSets l.toFinset f := by
    ext; simp only [List.mem_toFinset, faultList_spec l hl]
  have hc : (faultList l f).toFinset.card = (faultList l f).length := by
    rw [ht, faultList_length l hl]
  exact (Multiset.toFinset_card_eq_card_iff_nodup (m := (faultList l f : Multiset (Finset α)))).mp hc

/-- Eager evaluation has exactly one result per query, even if some earlier
query already found an obstruction. No claim about the cost of the oracle. -/
def eagerQueries (l : List α) (f : ℕ) (test : Finset α → Bool) : List Bool :=
  (faultList l f).map test

theorem eagerQueries_bounds (l : List α) (hl : l.Nodup) (f : ℕ) (hf : f ≤ l.length)
    (test : Finset α → Bool) :
    2^f ≤ (eagerQueries l f test).length ∧
      (eagerQueries l f test).length ≤ (l.length+1)*(l.length+1)^f := by
  rw [eagerQueries, List.length_map, faultList_length l hl]
  refine ⟨admissibleFaultSets_exponential _ _ (by rwa [List.toFinset_card_of_nodup hl]),?_⟩
  rw [admissibleFaultSets_card,List.toFinset_card_of_nodup hl]
  apply le_trans _ (show (∑ _j ∈ range (l.length+1), (l.length+1)^f) =
    (l.length+1)*(l.length+1)^f by simp).le
  apply sum_le_sum
  intro j _
  split_ifs with hj
  · exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans
      (Nat.pow_le_pow_right (by omega) hj))
  · exact Nat.zero_le _

variable {V : Type*} [DecidableEq V]

/-- For a vertex test, enumerate exactly the vertices other than u and v. -/
theorem covered_faultList (H : SimpleGraph V) (w : Sym2 V → ℝ) (k f : ℕ) (e : Sym2 V)
    (l : List V) (hl : l.Nodup) (hu : ∀ x, x ∈ l ↔ x ∉ e) :
    Covered H w k f e ↔ ∀ u v, s(u,v) = e → ∀ F ∈ faultList l f,
      ∃ p : H.Walk u v, Avoids F p ∧ walkWeight w p ≤ (k : ℝ)*w e := by
  constructor
  · intro h u v he F hF
    obtain ⟨hs,hc⟩ := (mem_admissibleFaultSets _ _ _).mp ((faultList_spec _ hl _ _).mp hF)
    apply h u v he F hc
    · exact fun hx => (hu u).mp (List.mem_toFinset.mp (hs hx)) (by simp [← he])
    · exact fun hx => (hu v).mp (List.mem_toFinset.mp (hs hx)) (by simp [← he])
  · intro h u v he F hc ha hb
    apply h u v he F
    rw [faultList_spec _ hl,mem_admissibleFaultSets]
    refine ⟨?_,hc⟩
    intro x hx
    rw [List.mem_toFinset,hu,← he,Sym2.mem_iff]
    rintro (rfl|rfl) <;> contradiction

/-- For an EFT query the universe may be all input edges except e.
Extra fault labels outside the current graph cannot affect the answer. -/
theorem edgeCovered_faultList (H : SimpleGraph V) (w : Sym2 V → ℝ) (k f : ℕ) (e : Sym2 V)
    (l : List (Sym2 V)) (hl : l.Nodup) (he : e ∉ l)
    (hu : ∀ d ∈ H.edgeSet, d ≠ e → d ∈ l) :
    EdgeCovered H w k f e ↔ ∀ u v, s(u,v) = e → ∀ F ∈ faultList l f,
      ∃ p : H.Walk u v, EdgeAvoids F p ∧ walkWeight w p ≤ (k : ℝ)*w e := by
  constructor
  · intro h u v huv F hF
    obtain ⟨hs,hc⟩ := (mem_admissibleFaultSets _ _ _).mp ((faultList_spec _ hl _ _).mp hF)
    exact h u v huv F hc (fun hx => he (List.mem_toFinset.mp (hs hx)))
  · intro h u v huv F hc heF
    have hm : F ∩ l.toFinset ∈ faultList l f := by
      rw [faultList_spec _ hl, mem_admissibleFaultSets]
      exact ⟨inter_subset_right,(card_le_card inter_subset_left).trans hc⟩
    obtain ⟨p,hp,hw⟩ := h u v huv _ hm
    refine ⟨p,?_,hw⟩
    intro d hd hdF
    exact hp d hd (mem_inter.mpr ⟨hdF,List.mem_toFinset.mpr
      (hu d (p.edges_subset_edgeSet hd) (fun hde => heF (hde ▸ hdF)))⟩)

end VFTSpanners
