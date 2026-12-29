import InitGuard
namespace Better.Balls
open Finset
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {v : V} {b e K F r s m : ℕ}

def Short (G J : SimpleGraph V) (v : V) (s r : ℕ) :=
  ∀ x ∈ ball G v s, ∀ y ∈ ball G v s, J.edist x y ≤ ↑(4*r : ℕ)

theorem attach_tree (G : SimpleGraph V) (v : V) (sr : s ≤ 2*r)
    (J : SimpleGraph V) (sub : J ≤ G) (cost : J.edgeSet.ncard ≤ K*e*(ball G v s).card) :
    ∃ H : SimpleGraph V, J ≤ H ∧ H ≤ G ∧
      H.edgeSet.ncard ≤ (1+K*e)*(ball G v (2*r)).card ∧ Short G H v s r := by
  obtain ⟨T,le,tc,treeDist⟩ := tree G v s
  refine ⟨T ⊔ J,le_sup_right,sup_le le sub,?_,?_⟩
  · apply le_trans _ (Nat.mul_le_mul_left _ (card_le_card (ball_mono sr)))
    rw [SimpleGraph.edgeSet_sup,add_mul,one_mul]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add tc cost)
  intro x hx y hy
  apply (SimpleGraph.edist_anti (show T ≤ T ⊔ J from le_sup_left)).trans
  have xdist : T.edist x v ≤ ↑s := by
    rw [SimpleGraph.edist_comm,treeDist x hx]
    exact in_ball.mp hx
  exact combine xdist ((treeDist y hy).le.trans (in_ball.mp hy)) (by omega)

def Equipped (G H : SimpleGraph V) (v : V) (b e K F r s d : ℕ) (big : Prop) :=
  H ≤ G ∧ H.edgeSet.ncard ≤ (1+K*e)*(ball G v (2*r)).card ∧
    (big → Short G H v (2*r) r ∧ Local G H (ball G v (2*r)) d ∧
      d*(b^2*e) ≤ 8*F*(ball G v (2*r)).card) ∧
    (¬ big → r < s ∧ s ≤ 2*r ∧ (layer G v s).card^4 ≤ (ball G v s).card*e^3 ∧
      Short G H v s r ∧ LayerExact G H v s)

theorem equip_cluster (G : SimpleGraph V) (v : V) (r : ℕ) (big : Prop)
    (inner : Promoted.{u} (Fintype.card V) K F b e)
    (vol : big → b^3*guardScale b e ≤ 64*(ball G v (2*r)).card)
    (choice : ¬ big → GuardChoice G v r e K) :
    ∃ H s d, Equipped G H v b e K F r s d big := by
  classical
  by_cases h : big
  · let S := ball G v (2*r)
    obtain ⟨J,d,⟨sub,jp⟩,jc,je⟩ := inner (W := ↥S) (G.induce (S : Set V))
      (by rw [Fintype.card_coe]; exact card_le_univ _) (by rw [Fintype.card_coe]; exact vol h)
    obtain ⟨L,le,cost,dist⟩ := lift_graph G S sub
    rw [Fintype.card_coe] at jc je
    obtain ⟨H,inc,subH,sz,short⟩ := attach_tree G v (le_refl (2*r)) L le (cost.trans jc)
    exact ⟨H,0,d,subH,sz,fun _ => ⟨short,fun x y =>
      (SimpleGraph.edist_anti inc).trans ((dist x y).trans (jp x y)),je⟩,fun nh => (nh h).elim⟩
  obtain ⟨s,rs,sr,thin,J,sub,jc,jp⟩ := choice h
  obtain ⟨L,le,cost,dist⟩ := lift_graph G (ball G v s) sub
  obtain ⟨H,inc,subH,sz,short⟩ := attach_tree G v sr L le (cost.trans jc)
  exact ⟨H,s,0,subH,sz,fun yes => (h yes).elim,fun _ => ⟨rs,sr,thin,short,
    fun x y hx hy => (SimpleGraph.edist_anti inc).trans ((dist x y).trans (jp x y hx hy).le)⟩⟩

end Better.Balls
