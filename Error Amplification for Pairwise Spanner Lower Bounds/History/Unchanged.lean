import History.Orbit
open SimpleGraph Finset Amplification Amplification.Product
open scoped Classical
namespace History
noncomputable section
variable {m u k : ℕ}
variable {N X : ℕ}

def cost (k : ℕ) := volume k + 2^k + 4
def wide (k : ℕ) := cost k * 2^k

lemma select (hk : 0 < k) (hm : 0 < m) (low : 2*m ≤ X) (up : X ≤ wide k * m^k) :
    ∃ R : Finset (Shape m hk), 2*R.card*m ≤ X ∧ X ≤ wide k * R.card * m := by
  let a := X/(2*m)
  let b := m^(k-1)
  have card : (univ : Finset (Shape m hk)).card = b := by
    rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_subtype_compl]
    simp [b]
  obtain ⟨R,_,size⟩ := exists_subset_card_eq (show min a b ≤
    (univ : Finset (Shape m hk)).card by rw [card]; exact min_le_right ..)
  refine ⟨R,?_,?_⟩
  · rw [size,mul_comm 2,mul_assoc]
    exact (Nat.mul_le_mul_right _ (min_le_left a b)).trans (Nat.div_mul_le_self _ _)
  · rw [size]
    rcases le_total b a with h|h
    · rw [min_eq_right h]
      apply up.trans_eq
      unfold b
      rw [power hk m]
      ring
    rw [min_eq_left h]
    have pos : 0 < a := Nat.div_pos low (by positivity)
    have l : X < a*(2*m)+2*m := Nat.lt_div_mul_add (by positivity)
    have t : 2*m ≤ a*(2*m) := Nat.le_mul_of_pos_left _ pos
    have w : 4 ≤ wide k := (Nat.le_add_left ..).trans
      (Nat.le_mul_of_pos_right (cost k) (by positivity))
    apply le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ w))
    linarith

/-- The original graph, a subset of its existing clique tokens, and
isolated padding. Every exact terminal budget from N^(1/k) to N. -/
theorem same_graph (hk : 0 < k) (hn : cost k ≤ N) (low : N ≤ X^k)
    (hi : X ≤ N) :
    ∃ (G : SimpleGraph (Fin N)) (T : Finset (Fin N)), T.card = X ∧
      ∀ H, Spans G H (T ×ˢ T) (2*k-1) →
        N*X^k ≤ wide k^(k+1)*H.edgeFinset.card^k := by
  have cp : 0 < cost k := by unfold cost; positivity
  obtain ⟨m,hm,l,h⟩ := Threshold.choose_scale cp (show 0 < 1 by decide) hk (N := N) (by simpa)
  rw [one_mul] at l h
  have mx : 2*m ≤ X := by
    apply (Nat.pow_le_pow_iff_left hk.ne').mp
    rw [mul_pow]
    exact (Nat.mul_le_mul_right _ (by unfold cost; omega : 2^k ≤ cost k)).trans (l.trans low)
  obtain ⟨R,r,s⟩ := select hk hm mx (hi.trans h)
  have vertices : Fintype.card (Tiny m k) ≤ N := by
    apply node_bound.trans
    simp only [card_univ,Clique.Side,Fintype.card_prod,Fintype.card_fin]
    apply le_trans _ l
    calc
      _ = volume k * m^k := by
        rw [← pow_succ,Nat.sub_add_cancel hk,mul_pow]
        unfold volume
        ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by unfold cost; exact (Nat.le_add_right ..).trans (Nat.le_add_right ..))
  have out : Extension.Target true N X (2*k-1) (R.card*m^2 : ℕ) 1 := by
    apply Extension.pad (P := endsOf hk R ×ˢ endsOf hk R) (small m k) (by norm_num)
      (show Extension.feasible true N X from ⟨by omega,hi⟩) vertices
    · simpa [Extension.count,square] using (few hk R).trans r
    · intro H hH
      rw [one_mul]
      exact_mod_cast unchanged hk R H hH
  obtain ⟨G,P,⟨T,e,rfl⟩,hard⟩ := out
  refine ⟨G,T,e,?_⟩
  intro H sp
  have z := hard H sp
  rw [one_mul] at z
  apply (Nat.mul_le_mul h (Nat.pow_le_pow_left s k)).trans
  have ze : R.card*m^2 ≤ H.edgeFinset.card := by exact_mod_cast z
  apply le_trans _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ze k))
  change wide k*m^k*_ ≤ _
  exact le_of_eq (by ring)

/-- The crossover with the two CE powers and the clique power. -/
theorem same_rates {a x : ℝ} (ha : 2 ≤ a) (hi : x < 1)
    (ce1 : (10*a-11)/(10*a-3) < x) (ce2 : (9*a-11)/(9*a-4) < x) :
    10/11+x*(a+3)/(11*a) < x+1/a ∧
    9/11+x*(2*a+4)/(11*a) < x+1/a ∧
    x*(1+1/a) < x+1/a ∧
    x+1/a < 2/3+x*(a+3)/(3*a) := by
  have p : 0 < a := by linarith
  have h := (div_lt_iff₀ (by linarith : 0 < 10*a-3)).mp ce1
  have g := (div_lt_iff₀ (by linarith : 0 < 9*a-4)).mp ce2
  have e := mul_pos (sub_pos.mpr hi) (show 0 < 2*a-3 by linarith)
  refine ⟨?_,?_,?_,?_⟩
  all_goals field_simp; linarith

/-- Black-box repeated amplification of a pairwise input with an
edge lower estimate no larger than t² cannot improve the clique scale. -/
theorem ceiling (hk : 0 < k) {e t : ℕ} (small : e ≤ t^2) :
    e*t^(k-1) ≤ t^k*t := by
  apply (Nat.mul_le_mul_right _ small).trans
  rw [power hk t]
  exact le_of_eq (by ring)
end
end History
