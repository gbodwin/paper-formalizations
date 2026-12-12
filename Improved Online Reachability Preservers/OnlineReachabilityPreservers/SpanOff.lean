import OnlineReachabilityPreservers.SpanEight

/-! The river parent cannot recur. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Span.Trace
open Finset
variable {n p W k g : ℕ} {rows : Fin p → List (Fin n)} {T : Fin p → Finset (Fin n)}
variable (w : Trace rows W k g T) (h : Clean rows k g)
include h

theorem active {a b : ℕ} (ab : a ≤ b) (bl : b ≤ w.l) (len : b-a = g+3)
    {P : Fin p} (start : w.v a ∈ T P) (stop : w.v b ∈ rows P)
    (off : ∀ j, a ≤ j → j < b → w.r j ≠ P)
    (lt : block rows W P (w.v b) < block rows W P (w.v a)) :
    ∃ i x, x ∈ T i ∧ ActiveCross rows W T i x (g+3) := by
  refine ⟨_,_,start,_,_,w.segment ab bl,?_,?_,?_,stop,lt,?_⟩
  · apply List.nodup_ofFn.mpr
    intro i j e
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with lt | eq | lt
    · have := w.spacing h (by omega) (by omega) e
      omega
    · exact eq
    have := w.spacing h (by omega) (by omega) e.symm
    omega
  · intro m
    obtain ⟨j,e⟩ := List.mem_ofFn.mp m
    exact off _ (by omega) (by omega) e
  · rw [List.length_ofFn,len]
  intro j m
  obtain ⟨q,e⟩ := List.mem_ofFn.mp m
  rw [← e]
  exact w.live (by omega)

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
  have preOff : ∀ j, 0 ≤ j → j < a → w.r j ≠ w.R :=
    fun j _ ja e => ja.not_ge (S.min'_le _ (mem_filter.mpr ⟨mem_range.mpr (ja.trans la),e⟩))
  have postOff : ∀ j, b+1 ≤ j → j < w.l → w.r j ≠ w.R :=
    fun j bj jl e => (show b < j from bj).not_ge (S.le_max' _ (mem_filter.mpr ⟨mem_range.mpr jl,e⟩))
  have ne := (w.diff a la ea).symm
  have ne' : block rows W w.R (w.v (b+1)) ≠ block rows W w.R (w.v w.l) := by
    rw [← same,← w.ends]
    exact w.diff b lb eb
  have near := w.down_seven h (Nat.zero_le a) la.le w.river.1 x ne preOff
  have far := w.down_seven h lb le_rfl y w.river.2.1 ne' postOff
  have l := w.small
  have cap := h.high
  have left : block rows W w.R (w.v a) < block rows W w.R (w.v 0) := by
    by_cases short : a ≤ g+7
    · exact (near.2 (by omega)).2
    apply lt_of_not_ge
    intro fail
    have step : SourceAudit.BeforeIn rows w.R (w.v 0) (w.v a) :=
      ⟨w.river.1,x,lt_of_not_ge fun ge => (lt_of_le_of_ne fail ne).not_ge (Nat.div_le_div_right ge)⟩
    have start := w.hit b lb
    rw [eb] at start
    exact w.eight h (by omega) la.le (by omega) preOff step
      (w.active h lb le_rfl (by omega) start w.river.2.1 postOff (far.2 (by omega)).2)
  have right : block rows W w.R (w.v w.l) < block rows W w.R (w.v (b+1)) := by
    by_cases short : w.l-(b+1) ≤ g+7
    · exact (far.2 short).2
    apply lt_of_not_ge
    intro fail
    have step : SourceAudit.BeforeIn rows w.R (w.v (b+1)) (w.v w.l) :=
      ⟨y,w.river.2.1,lt_of_not_ge fun ge => (lt_of_le_of_ne fail ne').not_ge (Nat.div_le_div_right ge)⟩
    exact w.eight h (by omega) le_rfl (by omega) postOff step
      (w.active h (Nat.zero_le a) la.le (by omega) w.startT x preOff (near.2 (by omega)).2)
  rw [← same,← w.ends] at right
  rcases ab.eq_or_lt with sameAB|lt
  · rw [sameAB] at left
    exact left.not_ge right.le
  have d := (w.descending h lt lb (ea.trans eb.symm)).2
  rw [ea] at d
  exact (d.trans left).not_ge right.le

end OnlineReachabilityPreservers.Span.Trace
