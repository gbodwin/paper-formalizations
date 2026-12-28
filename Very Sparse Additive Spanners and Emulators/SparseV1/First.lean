import SparseV1.Count

namespace SparseV1
open Finset SimpleGraph
attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V] [DecidableEq V]

def Spans (G K : SimpleGraph V) (size err : ℕ) : Prop :=
  K ≤ G ∧ K.edgeFinset.card ≤ size ∧
  ∀ x y, G.edist x y ≤ K.edist x y ∧ K.edist x y ≤ G.edist x y + err

theorem theorem_one (G : SimpleGraph V) (e m : ℕ) (he : 0 < e) (hm : 0 < m)
    (hn : Fintype.card V ≤ m*m*e) :
    ∃ K, Spans G K (8 * Fintype.card V * e) ((2 * scale (Fintype.card V)+8)*(3*m)) := by
  obtain ⟨A⟩ := build G (Fintype.card V) he hm
  refine ⟨A.K,A.sub,A.cost,?_⟩
  intro x y
  refine ⟨edist_anti A.sub,?_⟩
  by_cases hr : G.Reachable x y
  · obtain ⟨f,hx,hy,t⟩ := track_exists A.good.sub hr
    have hd : G.dist x y - 0 ≤ Fintype.card V := by
      have hc := card_le_univ (seg f 0 (G.dist x y))
      rw [seg,card_image_of_injOn t.inj,Nat.card_Icc] at hc
      omega
    have hs := (volume A.B A.good (Subset.refl A.S)).trans ((card_le_univ _).trans hn)
    have hs' := Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right hs he) hm
    have ht := (show (near A.B.clusters A.S (seg f 0 (G.dist x y))).card ≤ A.S.card from
      card_filter_le _ _).trans hs'
    have hc := A.stop _ _ _ t hd
    have he' := (distinct_exits A.good t).trans ht
    have hh := route_cost A.B A.good t (Nat.zero_le _) A.base A.strips A.mult
    rw [hx,hy,Nat.sub_zero] at hh
    rw [← hr.coe_dist_eq_edist, ← Nat.cast_add]
    exact hh.trans (ENat.natCast_le_natCast.mpr
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _))
  simp [edist_eq_top_of_not_reachable hr]
end SparseV1
