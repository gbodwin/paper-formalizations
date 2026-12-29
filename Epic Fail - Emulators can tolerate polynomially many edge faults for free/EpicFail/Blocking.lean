import EpicFail.Cycles

noncomputable section
open scoped ENNReal
namespace EpicFail
variable {V : Type*} [DecidableEq V] {E H C F J : Edges V} {w : Weight V}
  {e : Sym2 V} {k f : ℕ} {L : List (Sym2 V)}

omit [DecidableEq V] in
theorem sum_cap {m : ℕ} {b : ℝ≥0∞}
    (hc : C.card ≤ m) (hw : ∀ a ∈ C, w a ≤ b) : ∑ a ∈ C, w a ≤ m * b := by
  refine (C.sum_le_card_nsmul _ _ hw).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) bot_le

/-- The fault set can include arbitrary later and rejected edges. Only faults in
the current path matter. The last edge is available for the replacement route. -/
theorem hits_of_expensive (hc : Cycle C) (hs : C ⊆ E) (he : e ∈ C) (hne : e ∉ F)
    (hj : C.erase e ⊆ J) (hw : ∀ a ∈ C, w a ≤ w e)
    (bad : (↑(2*k-1 : ℕ) : ℝ≥0∞) * w e < update J (update (E \ F) w) e) :
    Hits C (J ∩ F) k := by
  let U := update (E \ F) w
  let S := C ∩ (J ∩ F)
  have upper : (↑(2*k-1 : ℕ) : ℝ≥0∞) * w e < ∑ a ∈ C.erase e, U a :=
    bad.trans_le (hc.bypass he hj)
  have safe : ∀ a ∈ C.erase e, a ∉ S → U a ≤ w e := by
    intro a ha hn
    have ha' := (Finset.mem_erase.mp ha).2
    have hnF : a ∉ F := fun h => hn (Finset.mem_inter.mpr
      ⟨ha', Finset.mem_inter.mpr ⟨hj ha,h⟩⟩)
    exact (update_direct (Finset.mem_sdiff.mpr ⟨hs ha',hnF⟩)).trans (hw a ha')
  have one : C.card ≤ 2*k → 0 < S.card := by
    intro h
    by_contra hn
    apply upper.not_ge
    apply sum_cap
    · rw [Finset.card_erase_of_mem he]; omega
    · exact fun a ha => safe a ha (fun hmem => hn (Finset.card_pos.mpr ⟨a,hmem⟩))
  refine ⟨one,?_⟩
  intro h
  have hpos := Finset.card_pos.mpr (show C.Nonempty from ⟨e,he⟩)
  by_cases hk : k = 0
  · have hempty : (C.erase e).card = 0 := by rw [Finset.card_erase_of_mem he]; omega
    rw [Finset.card_eq_zero.mp hempty, Finset.sum_empty] at upper
    exact (not_lt_of_ge bot_le upper).elim
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (one (by omega))
  obtain ⟨haC,haJF⟩ := Finset.mem_inter.mp ha
  have hae : a ∈ C.erase e := Finset.mem_erase.mpr
    ⟨fun eq => hne (eq ▸ (Finset.mem_inter.mp haJF).2),haC⟩
  by_contra htwo
  have unique := Finset.card_le_one.mp (show S.card ≤ 1 from le_of_not_gt htwo)
  have rest : C.erase a ⊆ E \ F := by
    intro b hb
    obtain ⟨hba,hbc⟩ := Finset.mem_erase.mp hb
    refine Finset.mem_sdiff.mpr ⟨hs hbc,fun hbf => hba ?_⟩
    have hbe : b ≠ e := fun eq => hne (eq ▸ hbf)
    exact unique b (Finset.mem_inter.mpr ⟨hbc, Finset.mem_inter.mpr
      ⟨hj (Finset.mem_erase.mpr ⟨hbe,hbc⟩),hbf⟩⟩) a ha
  have u : U a ≤ k * w e := by
    refine (hc.bypass haC rest).trans (sum_cap ?_ ?_)
    · rw [Finset.card_erase_of_mem haC]; omega
    · exact fun b hb => hw b (Finset.mem_erase.mp hb).2
  have v : ∑ b ∈ (C.erase e).erase a, U b ≤ (↑(k-1 : ℕ) : ℝ≥0∞) * w e := by
    apply sum_cap
    · rw [Finset.card_erase_of_mem hae, Finset.card_erase_of_mem he]; omega
    · intro b hb
      obtain ⟨hne',hb'⟩ := Finset.mem_erase.mp hb
      exact safe b hb' (fun ht => hne' (unique b ht a ha))
  apply upper.not_ge
  rw [← Finset.sum_erase_add _ U hae]
  refine (add_le_add v u).trans ?_
  rw [← add_mul, ← Nat.cast_add, show k - 1 + k = 2*k-1 by omega]

theorem ordered_run (rule : Rule V) (hn : L.Nodup) (hs : Sorted L w) :
    Ordered (run rule L) w (rank L) := by
  obtain ⟨hi,hw⟩ := ordered_list hn hs
  have sub := run_sub rule L
  exact ⟨fun _ ha _ hb => hi (sub ha) (sub hb),
    fun a ha b hb => hw a (sub ha) b (sub hb)⟩

/-- Lemma 3.2 with the section 2.1 convention. -/
theorem algorithm_one_blocks (hL : L.toFinset = E) (hn : L.Nodup) (hs : Sorted L w)
    (f k : ℕ) :
    let H := run (Need true E w f (2*k-1)) L
    ∃ B, Double H (rank L) k B ∧ B.card ≤ f * H.card := by
  let rule := Need true E w f (2*k-1)
  let H := run rule L
  have sub : H ⊆ E := hL ▸ run_sub rule L
  have ord := ordered_run rule hn hs
  apply pack_blocks
  intro e he
  obtain ⟨F,hF,hne,hbad⟩ := inserted (rule := rule) hn he
  refine ⟨prior H (rank L) e ∩ F, Finset.inter_subset_left,
    (Finset.card_le_card Finset.inter_subset_right).trans hF.2,?_⟩
  intro C hC hc hl
  refine hits_of_expensive hc (hC.trans sub) hl.1 (hne rfl) ?_ ?_ hbad
  · exact fun a ha => Finset.mem_filter.mpr ⟨hC (Finset.mem_erase.mp ha).2,hl.2 a ha⟩
  · intro a ha
    by_cases h : a = e
    · exact le_of_eq (congrArg w h)
    exact ord.2 e he a (hC ha) (hl.2 _ (Finset.mem_erase.mpr ⟨h,ha⟩))

theorem greedy_certificate (E : Edges V) (w : Weight V) (f k : ℕ) (hk : 0 < k) :
    ∃ H ⊆ E, EFT E H w f (2*k-1) ∧ ∃ r B, Ordered H w r ∧ Double H r k B ∧
      B.card ≤ f * H.card := by
  obtain ⟨L,hn,hs,hL⟩ := sorted_exists E w
  obtain ⟨B,hb,hsize⟩ := algorithm_one_blocks hL hn hs f k
  exact ⟨_, hL ▸ run_sub (Need true E w f (2*k-1)) L, algorithm_one_correct true hL hk,
    _, B, ordered_run _ hn hs,hb,hsize⟩

end EpicFail
