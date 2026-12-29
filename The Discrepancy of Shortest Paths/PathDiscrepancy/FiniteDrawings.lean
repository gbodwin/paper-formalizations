import PathDiscrepancy.Slots
import PathDiscrepancy.ThreeClasses

/-! Appendix A. Both finite support graphs are planar, with all ladder
and line graph incidences retained. The signs need only be given on keys. -/
namespace PathDiscrepancy.Ladder
open Finset Extrema

theorem finite_drawings (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] (n : ℕ) :
    planeGraphs R (fun u v : verts n => grid u v) ∧
    planeGraphs R (fun a b : keys n => line a b) := by
  let i : keys n → Slot := fun a => (mem_image.mp a.property).choose
  have key : ∀ a : keys n, keyAt (i a) = a.val := fun a =>
    (mem_image.mp a.property).choose_spec.2
  have inj : Function.Injective i := by
    intro a b e
    exact Subtype.ext ((key a).symm.trans ((congrArg keyAt e).trans (key b)))
  have sub : Function.Injective (fun u : verts n => u.val) := Subtype.val_injective
  refine ⟨⟨_,_,_,_,fun u v => forward_iff u v,(grid_layout.pull sub).plane R⟩,
    ⟨_,_,_,_,?_,(line_layout.pull inj).plane R⟩⟩
  intro a b
  exact (show line a.val b.val ↔ link (i a) (i b) ∨ link (i b) (i a) by
    rw [← key a,← key b,link_iff])

def extend {n : ℕ} (c : keys n → Bool) (e : Sym2 V) :=
  if h : e ∈ keys n then c ⟨e,h⟩ else false

theorem finite_embed {n : ℕ} {F : Finset (Finset ℕ)} {d : ℤ} (h : hard n F d)
    (c : keys n → Bool) :
    ∃ p ∈ family n F, p.Nodup ∧ p.IsChain grid ∧ p.toFinset ⊆ verts n ∧
      (Edges.edges p).IsChain line ∧ (Edges.edges p).Nodup ∧ Edges.row p ⊆ keys n ∧
      d ≤ 2 * |∑ e ∈ Edges.row p, sign (extend c e)| := by
  obtain ⟨p,hp,chain,nd,b⟩ := embed h (extend c)
  exact ⟨p,hp,(valid hp).1,(valid hp).2.1,(support hp).1,chain,nd,(support hp).2,b⟩

end PathDiscrepancy.Ladder
