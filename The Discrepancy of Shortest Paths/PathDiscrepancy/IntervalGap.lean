import PathDiscrepancy.PrefixRun

/-! §5.7. An interval in a residual row cannot straddle a surviving outsider. -/
namespace PathDiscrepancy
open Finset
universe u
variable {V : Type u} [DecidableEq V]
variable {P C : Finset (List V)} {Y : Finset V} {k : ℕ}

omit [DecidableEq V] in
theorem first_inside {a b c : V} {s t : List V} (ha : a ∉ s)
    (h : [a,b,c].Sublist (s ++ t)) : [a,b,c].Sublist t := by
  obtain ⟨l,r,eq,ls,rt⟩ := List.sublist_append_iff.mp h
  cases l with
  | nil =>
    rw [List.nil_append] at eq
    exact eq.symm ▸ rt
  | cons x l =>
    have e := (List.cons.inj eq).1
    exact (ha (e.symm ▸ ls.subset List.mem_cons_self)).elim

theorem interval_gap {a b c : V} {q : List V} (seg : retain Y q <:+: q)
    (ha : a ∈ Y) (hc : c ∈ Y) (sub : [a,b,c].Sublist q) : b ∈ Y := by
  obtain ⟨l,r,eq⟩ := seg
  have len := congrArg (fun p => (retain Y p).length) eq
  simp only [retain,List.filter_append,List.length_append,List.filter_filter,
    Bool.and_self] at len
  have emptyL : retain Y l = [] := List.length_eq_zero_iff.mp (by unfold retain; omega)
  have emptyR : retain Y r = [] := List.length_eq_zero_iff.mp (by unfold retain; omega)
  have left : a ∉ l := by
    intro m
    have e : a ∈ retain Y l := List.mem_filter.mpr ⟨m,decide_eq_true ha⟩
    simp [emptyL] at e
  have right : c ∉ r.reverse := by
    intro m
    have e : c ∈ retain Y r := List.mem_filter.mpr ⟨List.mem_reverse.mp m,decide_eq_true hc⟩
    simp [emptyR] at e
  rw [← eq,List.append_assoc] at sub
  have rev : [c,b,a].Sublist (r.reverse ++ (retain Y q).reverse) := by
    simpa using (first_inside left sub).reverse
  have m := (first_inside right rev).subset (show b ∈ [c,b,a] by simp)
  exact of_decide_eq_true (List.mem_filter.mp (List.mem_reverse.mp m)).2

theorem block_gap {a b c : V} {p q : List V} (hc : Undirected P)
    (hp : p ∈ P) (hq : q ∈ P) (ha : a ∈ block Y k p)
    (hz : c ∈ block Y k p) (hb : b ∈ Y \ (block Y k p).toFinset)
    (sub : [a,b,c].Sublist q) : False := by
  have h : ∀ x ∈ block Y k p, x ∈ Y := fun _ hx =>
    of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take hx)).2
  have filt : [a,b,c].Sublist (retain Y q) := by
    simpa [h a ha,h c hz,(mem_sdiff.mp hb).1,retain] using
      sub.filter (fun x => decide (x ∈ Y))
  have take : block Y k p <:+: retain Y p := (List.take_prefix _ _).isInfix
  exact (mem_sdiff.mp hb).2 (interval_gap (residual_segment hc hp hq take)
    (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hz) filt)

end PathDiscrepancy
