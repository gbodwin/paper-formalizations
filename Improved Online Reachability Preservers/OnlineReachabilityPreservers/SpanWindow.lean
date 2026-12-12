import OnlineReachabilityPreservers.SpanOrder
import OnlineReachabilityPreservers.SpanTicket

/-! Along a short competing segment choose a widest repetition.
The exterior and one copy of the repeated label are pairwise distinct. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Span.Trace
open Finset Detour
local notation "Before" => SourceAudit.BeforeIn
variable {n p W k g : ℕ} {rows : Fin p → List (Fin n)} {T : Fin p → Finset (Fin n)}
variable (w : Trace rows W k g T) (h : Clean rows k g)

theorem live {j} (jl : j < w.l) : (T (w.r j)).Nonempty := ⟨_,w.hit j jl⟩

include h
theorem window {a b : ℕ} (len : b = a+g+8) (bl : b ≤ w.l) (big : 2*g+12 < k)
    (off : ∀ i, a ≤ i → i < b → w.r i ≠ w.R) (forward : Before rows w.R (w.v a) (w.v b)) :
    ∃ i j, a ≤ i ∧ i+g+4 ≤ j ∧ j < b ∧ w.r i = w.r j ∧
      ∀ s t, a ≤ s → s < t → t < b → (s ≤ i ∨ j < s) → (t ≤ i ∨ j < t) →
        (w.r s).val ≠ (w.r t).val := by
  classical
  let pairs := (range b ×ˢ range b).filter fun e => a ≤ e.1 ∧ e.1 < e.2 ∧ w.r e.1 = w.r e.2
  have ne : pairs.Nonempty := by
    by_contra none
    refine (w.segment (by omega : a ≤ b) bl).forbidden ?_ ?_ forward ?_ h.free
    · have inj {i j} (ij : i < j) (jb : j < b-a) (eq : w.r (a+i) = w.r (a+j)) : False :=
        none ⟨(a+i,a+j),mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by dsimp; omega),
          mem_range.mpr (by dsimp; omega)⟩,by dsimp; omega,by dsimp; omega,eq⟩⟩
      apply List.nodup_ofFn.mpr
      intro i j e
      apply Fin.ext
      rcases lt_trichotomy i.val j.val with lt | eq | lt
      · exact (inj lt j.isLt e).elim
      · exact eq
      exact (inj lt i.isLt e.symm).elim
    · intro m
      obtain ⟨j,e⟩ := List.mem_ofFn.mp m
      exact off _ (by omega) (by omega) e
    rw [List.length_ofFn]
    omega
  obtain ⟨⟨i,j⟩,mem,best⟩ := exists_max_image pairs (fun e => e.2-e.1) ne
  simp only [pairs,mem_filter,mem_product,mem_range] at mem
  obtain ⟨⟨_,jb⟩,ai,ij,e⟩ := mem
  have gap := w.spacing h ij (by omega) e
  refine ⟨i,j,ai,gap,jb,e,?_⟩
  intro s t as' st tb left right eq
  have same : w.r s = w.r t := Fin.ext eq
  have bound : t-s ≤ j-i := best (s,t) (by simp only [pairs,mem_filter,mem_product,mem_range]; exact
    ⟨⟨by omega,tb⟩,as',st,same⟩)
  have := w.spacing h st (by omega) same
  omega

end OnlineReachabilityPreservers.Span.Trace
