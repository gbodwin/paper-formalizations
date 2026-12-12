import OnlineReachabilityPreservers.CascadeEdge

/-! The river parent cannot occur in the competing chain. A shortest
repetition in that chain therefore yields an off-path crossing. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Cascade.Quiet
open Detour OnlineReachabilityPreservers.Span Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p r k W : ℕ} {rows : Fin p → List (Fin n)}
  {T : Fin p → Finset (Fin n)}
variable (h : Quiet rows W k r T) (w : Trace rows W k (r+1) T)
include h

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
  have start := w.hit b lb
  rw [eb] at start
  have near := h.distance w (Nat.zero_le a) la.le w.river.1 w.startT x ne preOff
  have far := h.distance w lb le_rfl y start w.river.2.1 ne' postOff
  have small := w.small
  have high := h.high
  have left := near.2 (by omega)
  have right := far.2 (by omega)
  rw [← same,← w.ends] at right
  rcases ab.eq_or_lt with sameAB|lt
  · rw [sameAB] at left
    exact left.not_ge right.le
  have := h.spacing w lt lb (ea.trans eb.symm)
  omega

theorem exists_pair : ∃ d, w.Pair d := by
  by_contra! none
  have r := w.segment (Nat.zero_le w.l) le_rfl
  refine r.forbidden ?_ ?_ w.river (by simpa using w.small) h.free
  · apply List.nodup_ofFn.mpr
    intro i j e
    simp only [zero_add] at e
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with lt|eq|lt
    · exact (none _ ⟨_,_,lt,by omega,e,rfl⟩).elim
    · exact eq
    exact (none _ ⟨_,_,lt,by omega,e.symm,rfl⟩).elim
  intro hit
  obtain ⟨j,e⟩ := List.mem_ofFn.mp hit
  exact h.off w _ (by omega) e

theorem inside {d : ℕ} (pair : w.Pair d) :
    ∃ i x, x ∈ T i ∧ Cross rows W i x d := by
  classical
  have ex := h.exists_pair w
  obtain ⟨a,b,ab,bl,eq,len⟩ := Nat.find_spec ex
  have minimize {i j} (ij : i < j) (jl : j < w.l) (e : w.r i = w.r j) : b-(a+1) ≤ j-(i+1) :=
    len.trans_le (Nat.find_min' ex ⟨i,j,ij,jl,e,rfl⟩)
  have on := (w.step b bl).1
  rw [← eq] at on
  have diff := w.apart a b ab bl eq
  rw [w.same a (by omega)] at diff
  have nd : (w.labels (a+1) b).Nodup := by
    apply List.nodup_ofFn.mpr
    intro i j e
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with lt|same|lt
    · have := minimize (by omega) (by omega) e
      omega
    · exact same
    have := minimize (by omega) (by omega) e.symm
    omega
  have off (j : ℕ) (aj : a+1 ≤ j) (jb : j < b) : w.r j ≠ w.r a := by
    intro e
    have := minimize (by omega) (by omega) e.symm
    omega
  have drop := (h.gap w ab bl.le (w.step a (by omega)).2.1 (w.hit a (by omega)) on diff off nd).2
  refine ⟨_,_,w.hit a (by omega),_,_,w.segment ab bl.le,nd,?_,?_,on,drop⟩
  · intro hit
    obtain ⟨j,e⟩ := List.mem_ofFn.mp hit
    exact off _ (by omega) (by omega) e
  rw [List.length_ofFn]
  exact len.trans_le (Nat.find_min' ex pair)

end OnlineReachabilityPreservers.Cascade.Quiet
