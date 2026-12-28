import SparseV1.Demands
import SparseV1.Greedy

namespace SparseV1.Original
open Finset SimpleGraph SlackSparsification
attribute [local instance] Classical.propDecidable
variable {V : Type*} [DecidableEq V] [Fintype V] {G M : SimpleGraph V}
  {C R S : Family V} {e m : ℕ} {T : Finset V}

theorem claim_four_hits (Q : Family V) (he : 0 < e) (hm : 0 < m)
    (hc : Q.card ≤ Fintype.card V ^ 2) (hs : ∀ q ∈ Q, threshold m e < 32*q.card) :
    let n := Fintype.card V
    let r := threshold m e / 32 + 1
    ∃ T c, Greedy Q ((n/r+1)*rounds n) T ∅ c ∧
      T.card ≤ 32 * terminals n m e ∧ ∀ q ∈ Q, ∃ v ∈ T, v ∈ q := by
  intro n r
  have hd : ∀ q ∈ Q, r ≤ q.card := by
    intro q hq
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 32)).mpr (by rw [mul_comm];exact hs q hq)
  have hk : Q.card < 2^rounds n := by
    have h : n+1 < 2^scale (n+1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [rounds,mul_comm,pow_mul]
    exact hc.trans_lt ((Nat.pow_le_pow_left (Nat.le_succ n) 2).trans_lt
      ((Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)).trans_le
        (Nat.pow_le_pow_right (by positivity) (by decide : 2 ≤ 4))))
  obtain ⟨T,c,ht,hsize,_,hh⟩ := lemma_four Q (by unfold r;omega : 0 < r) hd _ hk
  refine ⟨T,c,ht,hsize.trans ?_,hh⟩
  unfold terminals
  rw [← mul_assoc]
  apply Nat.mul_le_mul_right
  have pos : 0 < threshold m e := by unfold threshold rad;positivity
  have h : n/r < 32*(2*n/threshold m e+1) := by
    apply Nat.lt_of_mul_lt_mul_right
    calc
      n/r * threshold m e ≤ n/r*(r*32) := Nat.mul_le_mul_left _ (by unfold r;omega)
      _ ≤ n*32 := by rw [← mul_assoc];exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      _ < 32*(2*n/threshold m e+1)*threshold m e := by
        have h1 : 2*n < (2*n/threshold m e+1)*threshold m e :=
          (Nat.div_lt_iff_lt_mul pos).mp (by omega)
        rw [mul_assoc 32];omega
  exact h

noncomputable local instance (priority := high) (G : SimpleGraph V) : Fintype G.edgeSet := G.fintypeEdgeSet

noncomputable def terminalEdges (G : SimpleGraph V) (T : Finset V) : SimpleGraph V :=
  graphOfEdges (((T ×ˢ T).filter fun z => G.Reachable z.1 z.2).image fun z => s(z.1,z.2))

theorem claim_four_emulator (B : Clustering G e C) (he : 0 < e)
    (cat : Catalogue G R (rad m e)) (hist : History R C m S)
    (sub : M ≤ G) (cost : M.edgeFinset.card ≤ 4*Fintype.card V)
    (ht : T.card ≤ 32 * terminals (Fintype.card V) m e)
    (hn : 0 < Fintype.card V) (hp : Fintype.card V ≤ threshold m e ^ 2 * e) :
    let n := Fintype.card V
    (preliminary G M C S ⊔ terminalEdges G T).edgeFinset.card ≤
      7*n*e + 10240*n*e*rounds n^2 := by
  intro n
  have hb := (before B he cat hist sub).2
  rw [edges_sup]
  apply (card_union_le _ _).trans
  apply Nat.add_le_add
  · unfold n;nlinarith [Nat.le_mul_of_pos_right (Fintype.card V) he]
  apply (graphOfEdges_card_le _).trans
  apply card_image_le.trans
  apply (card_filter_le _ _).trans
  rw [card_product,← sq]
  apply (Nat.pow_le_pow_left ht 2).trans
  rw [mul_pow]
  exact (Nat.mul_le_mul_left _ (terminal_square he hn hp)).trans_eq (by unfold n;ring)

/-- The subset's edge allowance is an explicit interface to [12].
The result holds for every subset graph U satisfying this allowance. -/
theorem claim_four_spanner (B : Clustering G e C) (he : 0 < e)
    (cat : Catalogue G R (rad m e)) (hist : History R C m S)
    (sub : M ≤ G) (cost : M.edgeFinset.card ≤ 4*Fintype.card V)
    (ht : T.card ≤ 32 * terminals (Fintype.card V) m e)
    (hp : Fintype.card V ≤ threshold m e * e^2)
    (U : SimpleGraph V) (A : ℕ)
    (budget : ∀ s : ℕ, 0 < s → T.card * rounds (Fintype.card V) ≤ s^2 →
      U.edgeFinset.card ≤ A * Fintype.card V * s) :
    let n := Fintype.card V
    (preliminary G M C S ⊔ U).edgeFinset.card ≤ 7*n*e + A*n*(18*e*rounds n^2) := by
  intro n
  have hb := (before B he cat hist sub).2
  rw [edges_sup]
  apply (card_union_le _ _).trans
  apply Nat.add_le_add
  · unfold n;nlinarith [Nat.le_mul_of_pos_right (Fintype.card V) he]
  have hr : 1 ≤ rounds n := by unfold rounds scale;omega
  apply budget _ (by positivity)
  have h := ht.trans (Nat.mul_le_mul_left _ (terminal_linear he hp))
  apply (Nat.mul_le_mul_right _ h).trans
  change 32*(3*e*rounds n)^2*rounds n ≤ (18*e*rounds n^2)^2
  calc
    _ ≤ 36*(3*e*rounds n)^2*rounds n*rounds n :=
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 32 ≤ 36))).trans
        (Nat.le_mul_of_pos_right _ hr)
    _ = _ := by ring

/-- Simultaneous instantiation of every selection and stopping condition
through line 17. The distortion guarantee for this rule fails separately. -/
theorem algorithm_four (G : SimpleGraph V) (he : 0 < e) (hm : 0 < m) :
    let d := rad m e
    let n := Fintype.card V
    ∃ (w : V → ℕ) (p : V → V → ℕ → V) (C S : Family V) (T : Finset V),
      Ranked w ∧ (∀ x y, G.Reachable x y → p x y 0 = x ∧ p x y (G.dist x y) = y ∧
        Best G w (p x y) 0 (G.dist x y)) ∧ Clustering G e C ∧
      History (pool G w d) C m S ∧ Stopped (pool G w d) C S m ∧
      T.card ≤ 32 * terminals n m e ∧ ∀ q ∈ requests G C S d p, ∃ v ∈ T, v ∈ q := by
  intro d n
  obtain ⟨w,hw⟩ := ranked_exists V
  obtain ⟨C,B⟩ := cluster G e he
  obtain ⟨S,hist,stop⟩ := finish (pool G w d) C hm
  have ex : ∀ x y : V, ∃ f : ℕ → V, G.Reachable x y →
      f 0 = x ∧ f (G.dist x y) = y ∧ Best G w f 0 (G.dist x y) := by
    intro x y
    by_cases hr : G.Reachable x y
    · obtain ⟨f,h⟩ := best_exists w hr
      exact ⟨f,fun _ => h⟩
    exact ⟨fun _ => x,fun h => (hr h).elim⟩
  choose p hp using ex
  have hb := query_bounds B he hm (catalogue G hw d) hist stop p (by
    intro x y h
    have t := (hp x y h).2.2
    exact ⟨t.t,t.available,t.intersects hw d⟩)
  obtain ⟨T,_,_,ht,hh⟩ := claim_four_hits _ he hm hb.1 hb.2
  exact ⟨w,p,C,S,T,hw,hp,B,hist,stop,ht,hh⟩
end SparseV1.Original
