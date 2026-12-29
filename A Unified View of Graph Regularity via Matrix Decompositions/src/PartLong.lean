import PartAvoid
noncomputable section
open scoped Classical RealInnerProductSpace
open Finset
namespace GraphRegularity.Gate.Intro
theorem length (V : Type) [Fintype V] :
    ∃ A : Mat V, ∀ i < Fintype.card V ^ 2, 0 < phi (GraphRegularity.input A (fun _ => 1))
        (atom (fun _ => (1:ℝ))) i := by
  let d := fun _ : V => (1:ℝ)
  let m := Fintype.card V^2
  let J := Σ i : Fin m, Fin i.val → Cut V
  let U (j : J) := Submodule.span ℝ (Set.range (fun t => atom d (j.2 t)))
  have proper (j : J) : U j ≠ ⊤ := by
    have v : Module.finrank ℝ (U j) ≤ j.1.val := by
      simpa [Set.finrank,U] using (finrank_range_le_card (R:=ℝ) (fun t => atom d (j.2 t)))
    intro eq
    rw [eq,finrank_top,finrank_euclideanSpace,Fintype.card_prod,←sq] at v
    exact Nat.not_le.mpr j.1.isLt v
  obtain ⟨x,hx⟩ := avoid U proper univ
  let A : Mat V := fun p => x p
  have e : GraphRegularity.input A d = x := by
    apply PiLp.ext;intro p;simp [GraphRegularity.input,A,root,d]
  refine ⟨A,?_⟩
  intro i hi
  change 0 < phi (GraphRegularity.input A d) (atom d) i
  rw [e]
  by_contra! h
  have zero : x-approx x (atom d) i=0 := by
    apply PiLp.ext
    intro p
    let C : Cut V := (fun u => decide (u = p.1), fun v => decide (v = p.2))
    have ht := abs_nonpos_iff.mp ((residual x (atom d) i C).trans
      (mul_nonpos_of_nonpos_of_nonneg h (norm_nonneg _)))
    rw [PiLp.inner_apply,Fintype.sum_eq_single p] at ht
    · simpa [atom,inside,C,d,root] using ht
    · intro q hq
      have hn : ¬(q.1 = p.1 ∧ q.2 = p.2) := fun hh => hq (Prod.ext hh.1 hh.2)
      simp [atom,inside,C,hn]
  obtain ⟨c,hc⟩ := expansion x (atom d) i
  apply hx ⟨⟨i,hi⟩,fun t => pick x (atom d) t.val⟩ (mem_univ _)
  unfold U
  rw [Submodule.mem_span_range_iff_exists_fun]
  exact ⟨c,hc.trans (sub_eq_zero.mp zero).symm⟩
end GraphRegularity.Gate.Intro
