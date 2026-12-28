import SparseV1.Size

namespace SparseV1.Original
open SimpleGraph Finset
attribute [local instance] Classical.propDecidable
variable {V : Type*} [DecidableEq V] [Fintype V] {G M : SimpleGraph V}
  {C R S : Family V} {T : Finset V}
noncomputable local instance (priority := high) (G : SimpleGraph V) : Fintype G.edgeSet :=
  G.fintypeEdgeSet

theorem first_printed (G : SimpleGraph V) (hn : 0 < Fintype.card V)
    (ε : ℝ) (lo : 0 ≤ ε) (hi : ε ≤ 1) :
    let n := Fintype.card V
    let b := (1:ℝ)/2-ε/2
    let e := param n ε
    let m := param n b
    ∃ (w : V → ℕ) (C S : Family V) (M : SimpleGraph V) (s r : ℕ),
      Ranked w ∧ Clustering G e C ∧ History (pool G w n) C m S ∧ Stopped (pool G w n) C S m ∧
      M ≤ G ∧ M.edgeFinset.card ≤ 4*n ∧ (∀ x y, G.Adj x y → M.edist x y ≤ ↑(2*scale n)) ∧
      Spans G (preliminary G M C S) s r ∧ (s : ℝ) ≤ 14*(n : ℝ)^((1:ℝ)+ε) ∧
      (r : ℝ) ≤ 4*(18*(scale n : ℝ)+6)*(n : ℝ)^b := by
  intro n b e m
  have hb : 0 ≤ b := by unfold b;linarith
  obtain ⟨hm,hb'⟩ := rounded hn hb
  have h := product (a:=b) (b:=ε) hn 2 1 (by unfold b;norm_num;ring)
  rw [sq,pow_one] at h
  obtain ⟨w,C,S,M,hw,B,hist,stop,sub,cost,mult,hs⟩ := algorithm_three G (rounded hn lo).1 hm h
  refine ⟨w,C,S,M,_,_,hw,B,hist,stop,sub,cost,mult,hs,?_,?_⟩
  · unfold n;push_cast;linarith [edge_round hn lo]
  unfold n;push_cast
  linarith [mul_le_mul_of_nonneg_left hb' (show (0:ℝ) ≤ 18*scale (Fintype.card V) + 6 by positivity)]

theorem emulator_size (hn : 0 < Fintype.card V) (ε : ℝ) (lo : 0 ≤ ε) (_hi : ε ≤ 1/5) :
    let n := Fintype.card V
    let e := param n ε
    let m := param n (1/6-5*ε/6)
    Clustering G e C → Catalogue G R (rad m e) → History R C m S →
      M ≤ G → M.edgeFinset.card ≤ 4*n →
      T.card ≤ 32*terminals n m e →
      ((preliminary G M C S ⊔ terminalEdges G T).edgeFinset.card : ℝ) ≤
        (14+20480*(rounds n : ℝ)^2)*(n : ℝ)^((1:ℝ)+ε) := by
  intro n e m B cat hist sub cost ht
  have h := product (a:=1/6-5*ε/6) (b:=ε) hn 6 5 (by ring)
  have hp : n ≤ threshold m e ^ 2 * e := h.trans_eq (by unfold m e n threshold rad;ring)
  have hh := claim_four_emulator B (rounded hn lo).1 cat hist sub cost ht hn hp
  apply (Nat.cast_le (α:=ℝ) |>.mpr hh).trans
  unfold e n;push_cast
  linarith [edge_round hn lo,mul_le_mul_of_nonneg_right (edge_round hn lo)
    (sq_nonneg (rounds (Fintype.card V) : ℝ))]

theorem spanner_size (hn : 0 < Fintype.card V) (ε : ℝ) (lo : 0 ≤ ε) (_hi : ε ≤ 1/4)
    (U : SimpleGraph V) (A : ℕ) :
    let n := Fintype.card V
    let e := param n ε
    let m := param n (1/3-4*ε/3)
    Clustering G e C → Catalogue G R (rad m e) → History R C m S →
      M ≤ G → M.edgeFinset.card ≤ 4*n →
      T.card ≤ 32*terminals n m e →
      (∀ s : ℕ, 0 < s → T.card * rounds n ≤ s^2 → U.edgeFinset.card ≤ A*n*s) →
      ((preliminary G M C S ⊔ U).edgeFinset.card : ℝ) ≤
        (14+36*(A:ℝ)*(rounds n : ℝ)^2)*(n : ℝ)^((1:ℝ)+ε) := by
  intro n e m B cat hist sub cost ht budget
  have h := product (a:=1/3-4*ε/3) (b:=ε) hn 3 4 (by ring)
  have hp : n ≤ threshold m e * e^2 := h.trans_eq (by unfold m e n threshold rad;ring)
  have hh := claim_four_spanner B (rounded hn lo).1 cat hist sub cost ht hp U A budget
  apply (Nat.cast_le (α:=ℝ) |>.mpr hh).trans
  unfold e n;push_cast
  linarith [edge_round hn lo,mul_le_mul_of_nonneg_right (edge_round hn lo)
    (show (0:ℝ) ≤ (A:ℝ)*(rounds (Fintype.card V) : ℝ)^2 by positivity)]

/-- The p. 10 observation on relaxing the subset-pair error, using the
repaired ordered route. The edge allowance is an input of this implication. -/
theorem flexible_error {e m : ℕ} (G : SimpleGraph V) (he : 0 < e) (hm : 0 < m) :
    let n := Fintype.card V
    let d := rad m e
    ∃ (K : SimpleGraph V) (T : Finset V), T.card ≤ terminals n m e ∧
      ∀ U : SimpleGraph V, U ≤ G →
        (∀ u ∈ T, ∀ v ∈ T, U.edist u v ≤ G.edist u v + d) →
        Spans G (K ⊔ U) (8*n*e+U.edgeFinset.card) (error n d + d) := by
  intro n d
  obtain ⟨K,T,hk,hsize,ht,hroute⟩ := prepare G he hm
  refine ⟨K,T,ht,?_⟩
  intro U hu hd
  have sub : K ≤ K ⊔ U := le_sup_left
  have sup := sup_le hk hu
  refine ⟨sup,?_,?_⟩
  · rw [edges_sup]; exact (card_union_le _ _).trans (Nat.add_le_add_right hsize _)
  intro x y
  refine ⟨edist_anti sup,?_⟩
  rw [Nat.cast_add,← add_assoc]
  rcases hroute x y with h|⟨u,hu,v,hv,h⟩
  · exact ((edist_anti sub).trans h).trans le_self_add
  apply ((K ⊔ U).edist_triangle (v:=v)).trans
  apply (add_le_add (((K ⊔ U).edist_triangle (v:=u)).trans
    (add_le_add (edist_anti sub) ((edist_anti (show U ≤ K ⊔ U from le_sup_right)).trans
      (hd u hu v hv)))) (edist_anti sub)).trans
  apply le_trans _ (add_le_add h le_rfl)
  have hl : G.edist u v ≤ G.edist u v + 2 := le_self_add
  rw [← add_assoc,add_right_comm]
  exact add_le_add (add_le_add (add_le_add le_rfl hl) le_rfl) le_rfl
end SparseV1.Original
