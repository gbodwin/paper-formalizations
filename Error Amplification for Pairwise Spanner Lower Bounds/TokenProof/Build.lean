import TokenProof.Bounds
open Finset SimpleGraph Amplification Amplification.Product
open scoped Classical
namespace TokenProof
noncomputable section
variable {V Y Q B : Type} [Fintype V] [Fintype Y] [Fintype Q] [Fintype B] [Nonempty B]
  {G : SimpleGraph V} {k h n t m p : ℕ}

structure ProductBound {W : Type} [Fintype W] (H : SimpleGraph W) (P : Finset (W × W))
    (n m p u h k : ℕ) : Prop where
  nodes : u^(k-1)*n ≤ Fintype.card W
  nodes' : Fintype.card W ≤ k*(u^(k-1)*(n+u))+k*k*u^k
  edges : H.edgeFinset.card ≤ k*(u^(k-1)*(2*m+u))+k*k*u^k
  terms : u^k ≤ (terminals P).card
  terms' : (terminals P).card ≤ 2*u^k
  pairs : P.card ≤ 8*load h k*p*u^(k-1)
  hardness : ∀ F, Spans H F P (2*k-1) → m*u^(k-1) ≤ 8*load h (k-1)*F.edgeFinset.card

theorem build (hh : 0 < h) (hk : 0 < k) (hy : 0 < Fintype.card Y) (color : TwoColor G)
    (endpt : Q × Bool → Y) (v : Y → V) (edge : Q × B ↪ Sym2 V)
    (owned : ∀ q b, Requires G (v (endpt (q,false))) (v (endpt (q,true))) (edge (q,b)))
    (gsize : G.edgeFinset.card ≤ 2*m) (large : m ≤ 2*(Fintype.card Q*Fintype.card B))
    (few : Fintype.card Q ≤ 4*p) :
    ∃ (u : ℕ) (W : Type) (_ : Fintype W) (H : SimpleGraph W) (P : Finset (W × W)),
      min (Fintype.card Y) (Fintype.card Q) ≤ u ∧ u ≤ 8*Fintype.card Y*h^2 ∧
      ProductBound H P (Fintype.card V) m p u h k := by
  obtain ⟨A,S,inst,a,f,g,ha,eq,reg,keep,lo,hi⟩ := arrange endpt hh hy
  let emb : A × B ↪ Sym2 V :=
    ⟨fun z => edge (z.1.val,z.2), fun x y e => by
      obtain ⟨e₁,e₂⟩ := Prod.mk.inj (edge.injective e)
      exact Prod.ext (Subtype.ext e₁) e₂⟩
  let parent := v ∘ g
  have req (q : A) (b : B) : Requires G (parent (f (q,false))) (parent (f (q,true))) (emb (q,b)) := by
    unfold parent
    rw [Function.comp_apply,Function.comp_apply,eq,eq]
    exact owned _ _
  let D := assign parent f emb req
  obtain ⟨left,right⟩ := ports_reg V reg
  obtain ⟨plan⟩ := plans ha hh left right k
  let T := ports V S
  let L := Leaves.graph G parent
  let u := Fintype.card S
  have ct : T.card = u := size V S
  obtain ⟨low,high⟩ := degree_sum hh reg
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_bool] at low high
  have ca := card_le_univ A
  have ownedCount : m ≤ 4*(T.card*a)*Fintype.card B := by
    have ub : Fintype.card Q ≤ 2*(T.card*a) := by rw [ct]; unfold u; omega
    exact large.trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ub)).trans_eq (by ring))
  have c := ports_used plan hk ha
  refine ⟨u,Node T k,inferInstance,graph L T k,requests plan hk,lo,hi,?_⟩
  rw [← ct]
  constructor
  · apply le_trans _ (nodes_lower (V := V ⊕ S) (T := T) ⟨0,hk⟩)
    rw [Fintype.card_sum]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right ..)
  · exact node_bound.trans_eq (by rw [Fintype.card_sum,ct])
  · apply edges_upper L T k |>.trans
    have l : L.edgeFinset.card ≤ G.edgeFinset.card + T.card := by
      rw [ct]; exact Leaves.edge_bound _ _
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (l.trans (Nat.add_le_add_right gsize _)))) _
  · exact c.1
  · exact c.2
  · have ub : T.card*a ≤ 8*p := by rw [ct]; unfold u; omega
    apply (count plan hk).trans
    rw [power hk]
    calc
      _ = load h k*T.card^(k-1)*(T.card*a) := by ring
      _ ≤ load h k*T.card^(k-1)*(8*p) := Nat.mul_le_mul_left _ ub
      _ = _ := by ring
  · intro F hs
    exact lower hh hk ownedCount (amplify plan D hk (leaves_color color parent) F hs)
end
end TokenProof
