import OnlineReachabilityPreservers.SpanTwins
import OnlineReachabilityPreservers.SpanInside

/-! The exterior of a widest pair has no repeated label. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Span.Trace
open Detour Finset
variable {n p W k g : ℕ} {rows : Fin p → List (Fin n)} {T : Fin p → Finset (Fin n)}
variable (w : Trace rows W k g T) (h : Clean rows k g)

def labels (a b : ℕ) := List.ofFn fun j : Fin (b-a) => w.r (a+j.val)

theorem mem_labels {a b : ℕ} {i} (m : i ∈ w.labels a b) :
    ∃ j, a ≤ j ∧ j < b ∧ w.r j = i := by
  obtain ⟨j,e⟩ := List.mem_ofFn.mp m
  exact ⟨a+j.val,by omega,by omega,e⟩

include h
theorem short_labels {a b : ℕ} (bl : b ≤ w.l) (short : b-a ≤ 4) :
    (w.labels a b).Nodup := by
  apply List.nodup_ofFn.mpr
  intro i j e
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with lt|eq|lt
  · have := (w.descending h (by omega) (by omega) e).1
    omega
  · exact eq
  have := (w.descending h (by omega) (by omega) e.symm).1
  omega

theorem widest :
    ∃ a b, a < b ∧ b < w.l ∧ w.r a = w.r b ∧
      (w.labels (b+1) w.l ++ w.labels 0 a).Nodup ∧
      w.r a ∉ w.labels (b+1) w.l ++ w.labels 0 a := by
  classical
  let S := (range w.l).filter w.Pair
  obtain ⟨d,pair⟩ := w.exists_pair h
  have nonempty : S.Nonempty := by
    obtain ⟨i,j,ij,jl,e,l⟩ := pair
    exact ⟨d,mem_filter.mpr ⟨mem_range.mpr (by omega),i,j,ij,jl,e,l⟩⟩
  obtain ⟨a,b,ab,bl,eq,len⟩ := (mem_filter.mp (S.max'_mem nonempty)).2
  have max {i j} (ij : i < j) (jl : j < w.l) (e : w.r i = w.r j) :
      j-(i+1) ≤ b-(a+1) := by
    rw [len]
    exact S.le_max' _ (mem_filter.mpr ⟨mem_range.mpr (by omega),i,j,ij,jl,e,rfl⟩)
  have right : (w.labels (b+1) w.l).Nodup := by
    apply List.nodup_ofFn.mpr
    intro i j e
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with lt|same|lt
    · exact (w.overlap h ab (by omega) (by omega) (by omega) eq e
        (fun _ _ lt jl e => (max lt jl e).trans (le_max_left ..))).elim
    · exact same
    exact (w.overlap h ab (by omega) (by omega) (by omega) eq e.symm
        (fun _ _ lt jl e => (max lt jl e).trans (le_max_left ..))).elim
  have left : (w.labels 0 a).Nodup := by
    apply List.nodup_ofFn.mpr
    intro i j e
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with lt|same|lt
    · exact (w.overlap h (by omega) (by omega) ab bl e eq
        (fun _ _ lt jl e => (max lt jl e).trans (le_max_right ..))).elim
    · exact same
    exact (w.overlap h (by omega) (by omega) ab bl e.symm eq
        (fun _ _ lt jl e => (max lt jl e).trans (le_max_right ..))).elim
  refine ⟨a,b,ab,bl,eq,List.nodup_append.mpr
    ⟨right,left,?_⟩,?_⟩
  · intro x hx y hy same
    subst y
    obtain ⟨i,bi,il,ei⟩ := w.mem_labels hx
    obtain ⟨j,_,ja,ej⟩ := w.mem_labels hy
    have := max (by omega) il (ej.trans ei.symm)
    omega
  intro hit
  rcases List.mem_append.mp hit with right|left
  · obtain ⟨i,bi,il,e⟩ := w.mem_labels right
    have := max (by omega) il e.symm
    omega
  obtain ⟨j,_,ja,e⟩ := w.mem_labels left
  have := max (by omega) bl (e.trans eq)
  omega

end OnlineReachabilityPreservers.Span.Trace
