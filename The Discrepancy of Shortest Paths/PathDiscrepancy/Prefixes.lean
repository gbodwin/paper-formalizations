import PathDiscrepancy.Retained

/-! Proposition 5.7. At extraction time the chosen prefix occupies an interval
of every test path after removing vertices of earlier blocks. This is the
interval needed for the contraction in Proposition 5.11, Case 2. -/
namespace PathDiscrepancy
open Finset
variable {V : Type*} [DecidableEq V]

theorem retain_sublist {b p : List V} (nd : p.Nodup) (h : b.Sublist p) :
    retain b.toFinset p = b := by
  have eq : retain b.toFinset b = b := by
    exact List.filter_eq_self.mpr (by simp)
  have sub : b.Sublist (retain b.toFinset p) := by
    have hh : (retain b.toFinset b).Sublist (retain b.toFinset p) := h.filter _
    rwa [eq] at hh
  have nb := nd.sublist h
  have nf : (retain b.toFinset p).Nodup := nd.filter _
  symm
  apply sub.eq_of_length_le
  rw [← List.toFinset_card_of_nodup nf,← List.toFinset_card_of_nodup nb,retain_toFinset]
  exact card_le_card inter_subset_left

theorem retain_subset {Y Z : Finset V} (h : Z ⊆ Y) (p : List V) :
    retain Z (retain Y p) = retain Z p := by
  unfold retain
  rw [List.filter_filter]
  apply List.filter_congr
  intro x _
  by_cases hx : x ∈ Z
  · simp [hx,h hx]
  · simp [hx]

theorem residual_segment {P : Finset (List V)} (hc : Undirected P)
    {Y : Finset V} {p b q : List V} (hp : p ∈ P) (hq : q ∈ P)
    (take : b <:+: retain Y p) :
    retain b.toFinset (retain Y q) <:+: retain Y q := by
  have sub : b.Sublist p := take.sublist.trans (List.filter_sublist)
  have bys : b.toFinset ⊆ Y := by
    intro x hx
    have mem := take.subset (List.mem_toFinset.mp hx)
    exact of_decide_eq_true (List.mem_filter.mp mem).2
  have bps : b.toFinset ⊆ p.toFinset := by
    intro x hx
    exact List.mem_toFinset.mpr (sub.subset (List.mem_toFinset.mp hx))
  have whole : retain q.toFinset b <:+: retain Y (retain q.toFinset p) := by
    rw [retain_comm]
    exact retain_infix _ take
  have small : retain q.toFinset b = retain b.toFinset (retain q.toFinset p) := by
    rw [retain_comm,retain_sublist (hc.1.simple p hp) sub]
  have big := retain_infix Y (hc.1.segment q hq p hp)
  rw [retain_subset bys]
  rw [small] at whole
  rcases hc.2 p hp q hq with e|e
  · rw [e,retain_subset bps] at whole
    exact whole.trans big
  · rw [e] at whole
    have rev (S : Finset V) (t : List V) : retain S t.reverse = (retain S t).reverse := by
      simp [retain]
    rw [rev,rev,retain_subset bps,List.reverse_infix] at whole
    exact whole.trans big

end PathDiscrepancy
