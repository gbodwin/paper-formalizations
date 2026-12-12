import OnlineReachabilityPreservers.SpanDescent

/-! Repeated parents move strictly backwards, and the river parent cannot recur. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Span.Trace
open Finset
variable {n p W k g : ℕ} {rows : Fin p → List (Fin n)} {T : Fin p → Finset (Fin n)}
variable (w : Trace rows W k g T) (h : Clean rows k g)
include h

theorem descending {a b : ℕ} (ab : a < b) (bl : b < w.l) (eq : w.r a = w.r b) :
    a+g+4 ≤ b ∧ block rows W (w.r a) (w.v b) < block rows W (w.r a) (w.v a) := by
  by_cases mid : ∃ j, a < j ∧ j < b ∧ w.r j = w.r a
  · obtain ⟨j,aj,jb,e⟩ := mid
    have left := descending aj (jb.trans bl) e.symm
    have right := descending jb bl (e.trans eq)
    rw [e] at right
    exact ⟨by omega,right.2.trans left.2⟩
  by_cases near : b-(a+1) ≤ g+7
  · have last := (w.step b bl).1
    rw [← eq] at last
    have ne := w.apart a b ab bl eq
    rw [w.same a (by omega)] at ne
    have res := (w.down_seven h ab bl.le (w.step a (by omega)).2.1 last ne
      (fun j aj jb e => mid ⟨j,aj,jb,e⟩)).2 near
    rw [← w.same a (by omega)] at res
    exact ⟨by omega,res.2⟩
  have l := w.small.trans h.high
  refine ⟨w.spacing h ab bl eq,lt_of_not_ge ?_⟩
  intro up
  have strict := lt_of_le_of_ne up (w.apart _ _ ab bl eq)
  have last := (w.step b bl).2.1
  have same := w.same b bl
  rw [← eq] at last same
  rw [same] at strict
  have shortcut : SourceAudit.BeforeIn rows (w.r a) (w.v a) (w.v (b+1)) :=
    ⟨(w.step a (by omega)).1,last,lt_of_not_ge fun le => strict.not_ge (Nat.div_le_div_right le)⟩
  refine clash h w.river ((w.segment (Nat.zero_le a) (by omega)).append
    (.cons shortcut (w.segment bl le_rfl))) ?_ ?_
  · simp only [List.mem_append,List.mem_cons,not_or]
    refine ⟨?_,Ne.symm (w.edge h (by omega : a < w.l) (Or.inl (by omega))),?_⟩
    · intro m
      obtain ⟨j,e⟩ := List.mem_ofFn.mp m
      exact w.edge h (by omega) (.inl (by omega)) e
    intro m
    obtain ⟨j,e⟩ := List.mem_ofFn.mp m
    exact w.edge h (by omega) (.inr (by omega)) e
  simp only [List.length_append,List.length_cons,List.length_ofFn]
  omega
termination_by b-a
decreasing_by all_goals omega

theorem off (i : ℕ) (hi : i < w.l) : w.r i ≠ w.R := by
  intro hit
  let S := (range w.l).filter fun j => w.r j = w.R
  have nonempty : S.Nonempty := ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,hit⟩⟩
  let a := S.min' nonempty
  let b := S.max' nonempty
  have ma : a ∈ S := S.min'_mem _
  have mb : b ∈ S := S.max'_mem _
  have ab : a ≤ b := S.le_max' _ ma
  obtain ⟨la,ea⟩ := mem_filter.mp ma
  obtain ⟨lb,eb⟩ := mem_filter.mp mb
  replace la := mem_range.mp la
  replace lb := mem_range.mp lb
  have x := (w.step a la).1
  have y := (w.step b lb).2.1
  have same := w.same b lb
  rw [ea] at x
  rw [eb] at y same
  have near := w.down_seven h (Nat.zero_le a) la.le w.river.1 x (w.diff a la ea).symm
    (fun j _ ja e => ja.not_ge (S.min'_le _ (mem_filter.mpr ⟨mem_range.mpr (ja.trans la),e⟩)))
  have far := w.down_seven h lb le_rfl y w.river.2.1 (by rw [← same,← w.ends]; exact w.diff b lb eb)
    (fun j bj jl e => (show b < j from bj).not_ge (S.le_max' _ (mem_filter.mpr ⟨mem_range.mpr jl,e⟩)))
  have l := w.small.trans h.high
  have left := (near.2 (by omega)).2
  have right := (far.2 (by omega)).2
  rw [← same,← w.ends] at right
  rcases ab.eq_or_lt with sameAB|lt
  · rw [sameAB] at left
    exact left.not_ge right.le
  have d := (w.descending h lt lb (ea.trans eb.symm)).2
  rw [ea] at d
  exact (d.trans left).not_ge right.le

end OnlineReachabilityPreservers.Span.Trace
