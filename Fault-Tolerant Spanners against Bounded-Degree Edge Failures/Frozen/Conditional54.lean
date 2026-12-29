prelude
import Run54
namespace Transfer54
open JointCover Prose51 Repair52 Branch38
variable {N t s D β f A ell b : Nat} {input : Graph N}

theorem transfer (hn : 0<N) (pf : 1≤f) (he : 0<ell) (ch : mode D β)
    (nd : input.Nodup) (loop : ∀ e ∈ input, e.1≠e.2)
    (hi : ExactOrder.Hypothesis N s A ell) :
    let t := depth N D ell
    (∃ law, Uses input D t f law) ∧
    ∀ law, Uses input D t f law →
      risk law (target input f s D A ell) ((N*N+1)*2) (N^3) := by
  let j := dial D ell (L N)
  have stop := stopping hn he ch hi
  obtain ⟨law,h,r⟩ := implemented hn (Nat.le_max_left 1 j) pf ch nd loop
  refine ⟨⟨law,h⟩,?_⟩
  intro l hl
  rw [unique hl h]
  by_cases cheapCase : cheap N D (max 1 j) f
  · have eq : law=[input] := h.elim (fun a => a.2) (fun a => (a.1 cheapCase).elim)
    rw [eq]
    obtain ⟨b,bp,g⟩ := Prose51.keep nd hn pf cheapCase (rho N D)
    exact sure (improve hn stop bp he g)
  · have p : 1 ≤ j := by
      apply Nat.le_of_not_gt
      intro small
      exact cheapCase (.inl (Nat.max_eq_left (Nat.le_of_lt small)))
    have bound : stretch D (max 1 j) ≤ ell := by
      rw [Nat.max_eq_right p];exact (maximal D ell (L N) he).2.1
    have better : ∀ Y, Goal input f (max 1 j) D Y → target input f s D A ell (id Y) := by
      rintro Y ⟨b,bp,g⟩
      exact improve hn stop bp bound g
    have m := Duo47.map_risk (g:=id) (Q:=target input f s D A ell) r better
    rw [List.map_id] at m
    exact m

theorem adaptive_1_14 (hn : 0<N) (pf : 1≤f) (he : 0<ell) (ch : mode D β)
    (nd : input.Nodup) (loop : ∀ e ∈ input, e.1≠e.2)
    (hi : ExactOrder.Improvement N s A ell) :
    let t := depth N D ell
    (∃ law, Uses input D t f law) ∧
    ∀ law, Uses input D t f law →
      risk law (target input f s D A ell) ((N*N+1)*2) (N^3) :=
  transfer hn pf he ch nd loop (ExactOrder.specialize hi)
end Transfer54
