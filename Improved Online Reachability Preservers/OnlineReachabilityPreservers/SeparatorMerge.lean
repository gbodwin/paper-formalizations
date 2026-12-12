import OnlineReachabilityPreservers.SeparatorCopies
import OnlineReachabilityPreservers.FullDisjointUnion

/-! Full competitors for the two sides of a cut can be merged. Isolated
vertices or paths and sides with no internal incidence are allowed. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Separator
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p k C M B v q u r : ℕ}

theorem merge (full : FullMaximum n p k B) (verts : v+u ≤ n) (paths : q+r ≤ p)
    {left : Family v q} {right : Family u r}
    (ls : ∀ i, (left i).Nodup) (lf : BridgeFree (Before left) k)
    (rs : ∀ i, (right i).Nodup) (rf : BridgeFree (Before right) k) :
    mass left + mass right ≤ B := by
  let label := finSumFinEquiv (m := q) (n := r)
  let vertex := finSumFinEquiv (m := v) (n := u)
  have simple (i : Fin (q+r)) : (finSumListRows left right i).Nodup := by
    apply List.Nodup.map vertex.injective
    change (sumListRows left right (label.symm i)).Nodup
    cases label.symm i with
    | inl a => exact (ls a).map Sum.inl_injective
    | inr a => exact (rs a).map Sum.inr_injective
  have sum : mass (finSumListRows left right) = mass left + mass right := by
    simp only [mass,finSumListRows,List.length_map]
    rw [Equiv.sum_comp label.symm (fun i => (sumListRows left right i).length),Fintype.sum_sum_type]
    simp [sumListRows]
  exact sum.ge.trans (full.bound verts paths _ simple
    (finSumListRows_full_of_simple left right ls rs lf rf))

namespace Minimum
variable (h : Minimum n p k C M B)
include h

theorem offer {rows : Family n p} (ss : ∀ i, (rows i).Nodup)
    (legal : HalfBridgeFree (Before rows) k) {S : Finset (Fin p × Fin n)}
    (sub : S ⊆ pieceIncidences rows univ) (vn : (S.image Prod.snd).card ≤ v)
    (qp : (S.image Prod.fst).card ≤ q) (sm : v+q < n+p) :
    ∃ out : Family v q, (∀ i, (out i).Nodup) ∧ BridgeFree (Before out) k ∧
      weight S.card ≤ 2*(C : ℚ)*(mass out + slots (v+q)) := by
  rcases eq_empty_or_nonempty S with rfl|ne
  · obtain ⟨base,bnd,ok,_⟩ := h.full.1
    obtain ⟨out,nd,allowed,_⟩ := exists_disjoint_copies_with_budgets
      (half := false) (k := k) (t := 0) base bnd ok (by simp : 0*n ≤ v) (by simp : 0*p ≤ q)
    refine ⟨out,nd,allowed,?_⟩
    have nonneg : 0 ≤ slots (v+q) :=
      le_trans (by positivity) (bounds _).2.2.1
    rw [card_empty,show weight 0 = 0 by simp [weight]]
    positivity
  obtain ⟨part,nd,ok,eq⟩ := power_restrict_incidences (half := true) (k := k) rows ss legal S sub
  obtain ⟨big,simple,free,total⟩ := exists_disjoint_copies_with_budgets
    (half := true) (k := k) (t := 1) part nd ok
    (by simpa using vn : 1*(S.image Prod.snd).card ≤ v)
    (by simpa using qp : 1*(S.image Prod.fst).card ≤ q)
  have upper := h.smaller_full ((card_pos.mpr (ne.image Prod.snd)).trans_le vn)
    ((card_pos.mpr (ne.image Prod.fst)).trans_le qp) sm big simple free
  rw [one_mul,eq] at total
  rw [← total]
  exact upper

end Minimum
end OnlineReachabilityPreservers.Comparison.Separator
