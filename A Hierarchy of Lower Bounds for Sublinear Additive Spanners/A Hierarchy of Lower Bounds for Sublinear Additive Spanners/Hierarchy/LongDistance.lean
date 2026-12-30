import Hierarchy.LongRate
set_option autoImplicit false
namespace Hierarchy.Upper
open FullBlock
variable {V : Type} {G S : Graph V} {K R : ℕ}

/-- All distances at the unchanged construction radius. The fee vanishes
at an explicit finite threshold depending on both K and R. -/
structure LongGuarantee (G S : SimpleGraph V) (K R : ℕ) : Prop where
  short : Sharp G S K R
  both : Preserves G S (FullBlock.bound K R)
  integral : ∀ x y, G.Reachable x y →
    R*(S.dist x y - G.dist x y) ≤ 4*K*G.dist x y + fee K R (G.dist x y)
  exact_tail : ∀ x y, G.Reachable x y →
    K*width R K*(R*(R+6)+2) ≤ 4*G.dist x y →
    R*(S.dist x y - G.dist x y) ≤ 4*K*G.dist x y

theorem Layers.longGuarantee (T : Layers G S K R 1 2) (hk : 2 ≤ K) (hr : 4 ≤ R) :
    LongGuarantee G.simple S.simple K R := by
  have h := T.sharp hk hr
  have bill (x y) (q : G.simple.Reachable x y) :
      R*(S.simple.dist x y - G.simple.dist x y) ≤
        4*K*G.simple.dist x y + fee K R (G.simple.dist x y) := by
    have w := ((shortest_iff (G := G)).mpr ⟨q,rfl⟩).1
    obtain ⟨e,⟨_,p,l⟩,c⟩ := T.fullSlope hr hk x y _ w
    obtain ⟨v,hv⟩ := toMathlib (G := S.simple) p
    have a := (SimpleGraph.dist_le v).trans (hv.trans_le l)
    exact (Nat.mul_le_mul_left R (show S.simple.dist x y - G.simple.dist x y ≤ e by omega)).trans
      (settle hr hk c)
  refine ⟨h,⟨h.original.1,?_⟩,bill,?_⟩
  · intro x y q
    refine ⟨(h.original.2 x y q).1,?_⟩
    let d := G.simple.dist x y
    unfold FullBlock.bound
    by_cases small : d ≤ R^K
    · rw [ite_eq_left small,sharpTarget,ite_eq_left small]
      exact h.power x y q small
    rw [ite_eq_right small]
    have u : (S.simple.dist x y:ℝ) ≤ d + ((S.simple.dist x y-d:ℕ):ℝ) := by
      exact_mod_cast (show S.simple.dist x y ≤ d+(S.simple.dist x y-d) by omega)
    exact u.trans (add_le_add_right (as_real hr (by omega : 0 < d) (bill x y q)) _)
  · intro x y q hd
    simpa [fee,hd] using bill x y q
end Hierarchy.Upper
