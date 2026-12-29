import Amplification.Statement
open SimpleGraph Finset
namespace Amplification
open scoped Classical
noncomputable section
open Product
variable {V : Type} [Fintype V] {G : SimpleGraph V} {P : Finset (V × V)} {k : ℕ}
lemma Blocks.origin {V : Type} {G : SimpleGraph V} {T : Finset V} {J R B : Type} [Fintype J] [Fintype R] (D : Blocks G T J R B) {k : ℕ} (hk : 0 < k) {p} (hp : p ∈ D.pairs hk) : ∃ q ∈ univ, D.demand hk q = p := mem_image.mp hp


lemma size_transfer {m p t b c j r : ℕ} (sz : Sizes m p t b c j r) (hk : 0 < k) :
    j*r^k ≤ 4*(p*t^(k-1)) ∧ m*t^(k-1) ≤ 2*32^k*(j*r^k*b) := by
  constructor
  · apply (Nat.mul_le_mul_left j (Nat.pow_le_pow_left sz.narrow k)).trans
    rw [power hk t,← mul_assoc,mul_comm j t]
    exact (Nat.mul_le_mul_right _ sz.few).trans_eq (mul_assoc ..)
  calc
    _ ≤ 2*(t*j*b)*t^(k-1) :=
      Nat.mul_le_mul_right _ (sz.forced.trans
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ sz.enough)))
    _ = 2*j*b*t^k := by rw [power hk t]; ring
    _ ≤ 2*j*b*(32*r)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left sz.wide _)
    _ = _ := by rw [mul_pow]; ring

theorem dense (h : Essential G P) (ht : 0 < (terminals P).card)
    (hm : (terminals P).card ≤ 2*G.edgeFinset.card) (hk : 0 < k) :
    Output (Fintype.card V) P.card (terminals P).card G.edgeFinset.card k := by
  obtain ⟨S,inst,j,r,b,c,hs,sz,⟨D⟩⟩ := allocate h ht hm
  let : NeZero b := ⟨sz.pos.ne'⟩
  let T := terminals P
  let U := Raw.ports T S
  let B := D.blocks T
  let A := (univ.image (first hk (T := U))) ∪ univ.image (last hk (T := U))
  have hn : T.card ≤ Fintype.card V := card_le_univ _
  obtain ⟨lo,hi⟩ := Raw.ports_card T S
  have up : U.card ≤ 10*T.card := by
    change Fintype.card S ≤ 4*T.card at hs
    unfold U; omega
  have vs : Fintype.card ((V ⊕ S) × Fin 2) ≤ 10*Fintype.card V := by
    rw [Fintype.card_prod,Fintype.card_sum,Fintype.card_fin]
    change Fintype.card S ≤ 4*T.card at hs
    omega
  have es : D.graph.edgeFinset.card ≤ 36*G.edgeFinset.card := by
    have h₁ := Leaves.edge_bound G D.parent
    have h₂ := Double.edge_bound (Leaves.graph G D.parent)
    unfold Raw.graph
    omega
  obtain ⟨pq,lb⟩ := size_transfer sz hk
  obtain ⟨tp,pt⟩ := terminal_bounds P
  refine finish (Product.graph D.graph U k) (B.pairs hk) A hk tp pt ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [mul_comm]
    apply le_trans _ (nodes_lower ⟨0,hk⟩)
    refine Nat.mul_le_mul (Nat.pow_le_pow_left lo _) ?_
    rw [Fintype.card_prod,Fintype.card_sum,Fintype.card_fin]; omega
  · exact node_bound.trans (growth hk vs (by change T.card ≤ _; omega) up)
  · simpa only [Fintype.card_fin] using (B.demand_count hk).trans (by
      rw [Fintype.card_fin,Fintype.card_fin]; exact pq)
  · have fi : Function.Injective (first hk (T := U)) := ports_inj _
    have small := card_le_card (show univ.image (first hk (T := U)) ⊆ A from subset_union_left)
    rw [card_image_of_injective _ fi,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at small
    exact (Nat.pow_le_pow_left lo _).trans small
  · have count : Fintype.card (Fin k → U) ≤ 10^k*T.card^k := by
      rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,← mul_pow]
      exact Nat.pow_le_pow_left up _
    apply (card_union_le ..).trans
    have u := card_univ.le.trans count
    exact (Nat.add_le_add (card_image_le.trans u) (card_image_le.trans u)).trans_eq
      (by unfold T; ring)
  · intro p hp
    obtain ⟨q,_,rfl⟩ := Blocks.origin B hk hp
    exact mem_product.mpr ⟨mem_union_left _ (mem_image_of_mem _ (mem_univ (B.start q))),
      mem_union_right _ (mem_image_of_mem _ (mem_univ (B.finish q)))⟩
  · exact (edges_upper D.graph U k).trans (growth hk es (by omega) up)
  · intro H hH
    apply lb.trans
    apply Nat.mul_le_mul_left
    simpa only [Fintype.card_fin] using B.amplify hk (Double.colored _) H hH
end
end Amplification
