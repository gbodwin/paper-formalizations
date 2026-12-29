import OptimalInner.Emulator

/-! Theorem 1.5 in the fixed-budget quantifier order of the proof.
Arbitrarily large graph orders, one positive constant per budget, and
a 14th-power inequality with no implicit rounding conventions. -/
namespace OptimalInner.Clique
open Outer Pipe

variable {a r b t C : ℤ} {ψ : ℕ}

theorem true_order (hr : 4 ≤ r) (ha : 8*r ≤ a)
    (hp : 0 < ψ) (ht : 1 ≤ t) (eψ : (ψ : ℤ) = 32*t) :
    t ≤ a → t ≤ ((graph (by omega : 0 < r) ha hp).nodes.card : ℤ) ∧
      ((graph (by omega : 0 < r) ha hp).nodes.card : ℤ) ≤ 68*t*a^3*r^2 := by
  intro ta
  rw [graph_order hr ha hp]
  have ap : 1 ≤ a := by omega
  have rp : 1 ≤ r := by omega
  have edge := (theorem_4_1 hr ha).2.2.1.2
  have h₁ : a ≤ a^3 := by
    simpa using pow_le_pow_right₀ ap (show 1 ≤ 3 by decide)
  have h₂ := le_mul_of_one_le_right (show 0 ≤ a^3 by omega) (one_le_pow₀ rp (n := 2))
  have hn := Int.natCast_nonneg (undirected a r (dirs r)).card
  have pp : 0 ≤ (ψ : ℤ)-1 := by omega
  constructor
  · linarith only [ta,h₁,h₂,mul_nonneg hn pp,ht]
  · have h₃ := mul_le_mul_of_nonneg_right edge pp
    rw [eψ] at h₃ ⊢
    linarith only [h₃,mul_le_mul_of_nonneg_right ht (show 0 ≤ a^3*r^2 by omega),
      show 0 ≤ a^3*r^2 by omega]

theorem fixed_budget (C : ℕ) :
    ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, ∃ (G : Graph (Point End)) (δ : ℕ),
      M < G.nodes.card ∧ G.nodes.card ≤ K*δ^14 ∧
      ∀ (E : Type) [DecidableEq E] [Fintype E] (H : Weighted (Point End) E),
        Fintype.card E ≤ C*G.nodes.card → H.Noncontracting G.adj → ¬H.Upper G.adj δ := by
  let b := 285212672*C+4
  have big : 285212672*(C : ℤ) < (b : ℤ) := by unfold b; omega
  have bp : 4 ≤ (b : ℤ) := by omega
  refine ⟨2228224*b^5,Nat.mul_pos (by decide) (pow_pos (by omega) _),?_⟩
  intro M
  let t := M+1
  let r := (b : ℤ)*(t : ℤ)^2
  let a := 32*(t : ℤ)*r
  let ψ := 32*t
  have tp : 1 ≤ (t : ℤ) := by unfold t; omega
  have hp : 0 < ψ := by unfold ψ; omega
  have er : r = (b : ℤ)*(t : ℤ)^2 := rfl
  have ea : a = 32*(t : ℤ)*r := rfl
  have hr : 4 ≤ r := bp.trans (le_mul_of_one_le_right (by omega) (one_le_pow₀ tp))
  have ha : 32*r ≤ a := by linarith [mul_le_mul_of_nonneg_right tp (show 0 ≤ r by omega)]
  have ha' : 8*r ≤ a := by omega
  have ht : (t : ℤ) ≤ a := by linarith [mul_le_mul_of_nonneg_left hr (show 0 ≤ (t : ℤ) by omega)]
  let G := graph (by omega : 0 < r) ha' hp
  have order : (t : ℤ) ≤ (G.nodes.card : ℤ) ∧ (G.nodes.card : ℤ) ≤ 68*t*a^3*r^2 :=
    true_order hr ha' hp tp (by unfold ψ; simp) ht
  obtain ⟨few,size,slack,small⟩ := scale tp (Int.natCast_nonneg C) big er ea order.2 hr
  refine ⟨G,t,by have := order.1; unfold t at this; omega,by exact_mod_cast size,?_⟩
  intro E _ _ H budget lower
  apply lemma_5_4 hp hr ha' slack (by unfold ψ; omega) H _ lower
  have h := Nat.mul_le_mul_left 32 budget
  have hc : 32*(C*G.nodes.card) < (family a r (dirs r)).card := by
    rw [← Nat.mul_assoc]
    exact_mod_cast few
  exact h.trans_lt hc

end OptimalInner.Clique

/-! Lemma 5.3. Give a subgraph every subdivision edge for free. The
only constraint below is the number of distinct available clique edges.
The printed strict threshold is cleared of denominators. -/
namespace OptimalInner.Clique
open Outer Pipe
variable {a r : ℤ} {ψ δ : ℕ}

theorem lemma_5_3 (hp : 0 < ψ) (hr : 4 ≤ r) (ha : 8*r ≤ a)
    (slack : 8*r*δ ≤ a) (small : δ < ψ) (s : Finset Key)
    (few : 8*r*((s.card : ℤ)+(family a r (dirs r)).card) <
      a*((family a r (dirs r)).card : ℤ)) :
    ∃ d ∈ family a r (dirs r), ∀ n,
      Travel ((bundle a r hp).Edge (Inside a r s)) (.inl (start d)) (.inl (stop a r d)) n →
      ψ*steps a r d + (demand a r d).card + δ < n := by
  classical
  let paths := family a r (dirs r)
  let present := fun d => demand a r d ∩ s
  have rp : 0 < r := by omega
  by_contra! short
  have lower (d : Label) (hd : d ∈ paths) :
      a ≤ 8*r*(((present d).card : ℤ)+1) := by
    obtain ⟨n,w,cheap⟩ := short d hd
    have len := (claim_5_2 rp ha (valid_dirs r) hd).1
    have missing_le : (demand a r d \ s).card ≤ δ := by
      rcases contraction_detour (hp := hp) rp ha hd w with h | h
      · rw [Nat.mul_succ] at h
        omega
      · omega
    have card : (steps a r d : ℤ) ≤ ((present d).card : ℤ)+1+δ := by
      have := Finset.card_sdiff_add_card_inter (demand a r d) s
      unfold present
      omega
    linarith only [(family_iff.mp hd).2, slack,
      mul_le_mul_of_nonneg_left card (show 0 ≤ r by omega)]
  have dis : (paths : Set Label).PairwiseDisjoint present := by
    intro d hd e he ne
    exact (claim_5_1 rp ha (valid_dirs r) hd he ne).mono
      Finset.inter_subset_left Finset.inter_subset_left
  have sub : paths.biUnion present ⊆ s := by
    intro k hk
    obtain ⟨d,-,h⟩ := Finset.mem_biUnion.mp hk
    exact (Finset.mem_inter.mp h).2
  have card := Int.ofNat_le.mpr (Finset.card_le_card sub)
  rw [Finset.card_biUnion dis,Nat.cast_sum] at card
  have bound := Finset.sum_le_sum lower
  rw [Finset.sum_const,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const] at bound
  simp only [nsmul_eq_mul,mul_one] at bound
  change 8*r*((s.card : ℤ)+paths.card) < a*(paths.card : ℤ) at few
  linarith only [few,bound,mul_le_mul_of_nonneg_left card rp.le]

end OptimalInner.Clique
