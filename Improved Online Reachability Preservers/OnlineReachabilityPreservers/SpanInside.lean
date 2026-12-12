import OnlineReachabilityPreservers.SpanOrder

/-! A shortest repeated pair supplies a crossing on distinct intermediate rows. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Span
open Detour Finset
variable {n p W k : ℕ} {rows : Fin p → List (Fin n)} {T : Fin p → Finset (Fin n)}

def Cross (rows : Fin p → List (Fin n)) (W : ℕ) (i : Fin p) (x : Fin n) (d : ℕ) : Prop :=
  ∃ y a, Route rows x y a ∧ a.Nodup ∧ i ∉ a ∧ a.length ≤ d ∧
    y ∈ rows i ∧ block rows W i y < block rows W i x

def Supply (rows : Fin p → List (Fin n)) (W : ℕ) (T : Fin p → Finset (Fin n)) : Prop :=
  ∀ i x, x ∈ T i → ∀ d ≤ 7, Cross rows W i x d → ∀ R t, t ∈ T R →
    ∃ y a, Route rows t y a ∧ a.Nodup ∧ R ∉ a ∧ a.length ≤ d ∧
      y ∈ rows R ∧ block rows W R y < block rows W R t ∧ ∀ j ∈ a, T j = ∅

namespace Trace
variable (w : Trace rows W k T) (h : Clean rows k)

def Pair (d : ℕ) : Prop := ∃ i j, i < j ∧ j < w.l ∧ w.r i = w.r j ∧ j-(i+1) = d

include h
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
  exact w.off h _ (by omega) e

theorem inside {d : ℕ} (pair : w.Pair d) :
    ∃ i x, x ∈ T i ∧ Cross rows W i x d := by
  classical
  have ex := w.exists_pair h
  obtain ⟨a,b,ab,bl,eq,len⟩ := Nat.find_spec ex
  have minimize {i j} (ij : i < j) (jl : j < w.l) (e : w.r i = w.r j) : b-(a+1) ≤ j-(i+1) :=
    len.trans_le (Nat.find_min' ex ⟨i,j,ij,jl,e,rfl⟩)
  have drop := (w.descending h ab bl eq).2
  rw [w.same a (by omega)] at drop
  have on := (w.step b bl).1
  rw [← eq] at on
  refine ⟨_,_,w.hit a (by omega),_,_,w.segment ab bl.le,?_,?_,?_,on,drop⟩
  · apply List.nodup_ofFn.mpr
    intro i j e
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with lt|same|lt
    · have := minimize (by omega) (by omega) e
      omega
    · exact same
    have := minimize (by omega) (by omega) e.symm
    omega
  · intro hit
    obtain ⟨j,e⟩ := List.mem_ofFn.mp hit
    have := minimize (by omega) (by omega) e.symm
    omega
  rw [List.length_ofFn]
  exact len.trans_le (Nat.find_min' ex pair)

end Trace
end OnlineReachabilityPreservers.Span
