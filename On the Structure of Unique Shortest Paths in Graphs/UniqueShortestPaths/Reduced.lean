import UniqueShortestPaths.Grouping
import UniqueShortestPaths.Flow

/-! §3.2. A rival multiflow yields a different reduced system with the same
boundary. Using the simple decomposition in Fact 3.8 avoids any further splits.
Fixed aggregate arc loads ensure that no vertex can become isolated. -/
noncomputable section
namespace UniqueShortestPaths
open scoped Classical
open Finset
variable {V I : Type*}

theorem incident {p : Path V} (hp : p.Proper) (hl : 2 ≤ p.nodes.length) {x : V}
    (hx : x ∈ p.nodes) : ∃ e : Arc V, 0 < p.flow e ∧ (x = e.val.1 ∨ x = e.val.2) := by
  induction p with
  | last => simp [Path.nodes] at hl
  | step a p ih =>
    by_cases h : x = a ∨ x = p.source
    · exact ⟨_,Path.flow_head hp.1,h⟩
    have hm := (List.mem_cons.mp hx).resolve_left fun e => h (.inl e)
    have hl' : 2 ≤ p.nodes.length := by
      cases p with
      | last b => exact False.elim (h (.inr (by simpa [Path.nodes,Path.source] using hm)))
      | step b q => cases q <;> simp [Path.nodes]
    obtain ⟨e,he,he'⟩ := ih hp.2 hl' hm
    exact ⟨e,add_pos_of_nonneg_of_pos (edge_nonneg a p.source e) he,he'⟩

variable [Fintype V] {W : Weights V}

theorem covered_iff (hn : 0 ≤ W) (hl : ∀ p, 0 < W p → 3 ≤ p.val.nodes.length) :
    Covered W ↔ ∀ v, ∃ q, 0 < W q ∧ v ∈ q.val.nodes := by
  constructor
  · intro h v
    obtain ⟨e,he,hv⟩ := h v
    obtain ⟨q,hq,hq'⟩ := (total_pos hn Path.nonneg e).mp he
    refine ⟨q,hq,?_⟩
    rcases hv with rfl|rfl
    · exact Path.source_of_flow hq'
    · exact Path.flow_in hq'
  · intro h v
    obtain ⟨q,hq,hv⟩ := h v
    obtain ⟨e,he,hv'⟩ := incident (atom_proper q) (le_trans (by decide) (hl q hq)) hv
    exact ⟨e,(total_pos hn Path.nonneg e).mpr ⟨q,hq,he⟩,hv'⟩

theorem separate_iff (hn : 0 ≤ W) : Separate W ↔
    ∀ (p q : Atom V), 0 < W p → 0 < W q → ∀ e, 0 < p.val.flow e → ¬ 0 < q.val.ends e := by
  constructor
  · intro h p q hp hq e he he'
    have h1 := h e ((total_pos hn Path.nonneg e).mpr ⟨p,hp,he⟩)
    exact ((total_pos hn ends_nn e).mpr ⟨q,hq,he'⟩).ne' h1
  · intro h e he
    refine le_antisymm (le_of_not_gt fun hd => ?_) (total_nn hn ends_nn e)
    obtain ⟨p,hp,hp'⟩ := (total_pos hn Path.nonneg e).mp he
    obtain ⟨q,hq,hq'⟩ := (total_pos hn ends_nn e).mp hd
    exact h p q hp hq e hp' hq'

theorem long_of_fits {p q : Atom V} (hne : p.val.source ≠ p.val.target)
    (hfit : Fits p q) (hn : 0 ≤ W) (hsep : Separate W) (hq : 0 < W q) :
    3 ≤ q.val.nodes.length := by
  have hp := atom_proper q
  have hn' := (separate_iff hn).mp hsep q q hq hq
  rcases q with ⟨q,h⟩
  cases q with
  | last a =>
    rcases hfit with ⟨hs,ht⟩|⟨_,_,he,_⟩
    · exact False.elim (hne (hs.symm.trans ht))
    · cases he
  | step a q =>
    cases q with
    | last b =>
      let e : Arc V := ⟨(a,b),hp.1⟩
      exact False.elim (hn' e (Path.flow_head hp.1)
        (by simp [Path.ends,Path.source,Path.target,edge_apply,e]))
    | step b t => cases t <;> simp [Path.nodes]

variable [Fintype I] {P : I → Atom V}

theorem alternative_reduced (hr : Reduced (tally P)) (hs : ∀ i, (P i).val.Simple)
    (hc : Consistent (paths P)) (hn : ¬ Rigid (multiflow (paths P))) :
    ∃ W, Reduced W ∧ boundary W = boundary (tally P) ∧ W ≠ tally P := by
  unfold Rigid at hn
  push Not at hn
  obtain ⟨G,hG,hne⟩ := hn
  choose B hb hl using fun i => fibre_exists (P i) (hG.1 i) (hG.2.1 i)
  let W := ∑ i, B i
  have hn' : 0 ≤ W := by
    intro q
    rw [show W = ∑ i, B i from rfl, Finset.sum_apply]
    exact sum_nonneg fun i _ => (hb i).nn q
  have he : demand W = demand (tally P) := by
    unfold W
    rw [map_sum,demand,total_tally]
    exact sum_congr rfl fun i _ => (hb i).ends
  have hf : load W = load (tally P) := by
    unfold W
    rw [map_sum,load,total_tally]
    exact (sum_congr rfl (fun i _ => hl i)).trans hG.2.2
  have hsep : Separate W := by
    unfold Separate
    rw [hf,he]
    exact hr.separate
  refine ⟨W,⟨hn',?_,?_,hsep⟩,by rw [boundary_eq,boundary_eq,hf,he],?_⟩
  · intro q hq
    have hx : ∃ i, 0 < B i q := by
      by_contra hh
      push Not at hh
      apply hq.not_ge
      unfold W
      rw [Finset.sum_apply]
      exact sum_nonpos fun i _ => hh i
    obtain ⟨i,hi⟩ := hx
    exact long_of_fits (hr.distinct_ends hs i) ((hb i).fits q hi) hn' hsep hq
  · unfold Covered
    rw [hf]
    exact hr.covered
  · intro eq
    apply hne
    funext i
    have hpoint : B i = point (P i) := by
      apply (hb i).point_of_tally hr hs hc
      intro q hq
      rw [← eq]
      unfold W
      rw [Finset.sum_apply]
      exact sum_pos' (fun j _ => (hb j).nn q) ⟨i,mem_univ i,hq⟩
    rw [← hl i,hpoint,load,total_point]
    rfl

/-- Theorem 3.12 for ordinary sets, indexed without duplicates. The rival is
an arbitrary positive real weighting of its support, including simple cycles. -/
theorem theorem_3_12 (P : I → Atom V) (hi : Function.Injective P)
    (hr : Reduced (tally P)) (hk : 2 ≤ Fintype.card I) :
    Strong (paths P) ↔ (∀ i, (paths P i).Simple) ∧ Consistent (paths P) ∧
      ¬ ∃ W, Reduced W ∧ boundary W = boundary (tally P) ∧ W ≠ tally P := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  constructor
  · intro h
    obtain ⟨hs,hc⟩ := strong_regular h
    refine ⟨hs,hc,?_⟩
    rintro ⟨W,hw,he,hn⟩
    exact hn (unique_reduced i hr hi h hw he)
  · rintro ⟨hs,hc,hn⟩
    apply (theorem_3_5 _ hs hk).mpr
    exact Classical.byContradiction fun h => hn (alternative_reduced hr hs hc h)

end UniqueShortestPaths
