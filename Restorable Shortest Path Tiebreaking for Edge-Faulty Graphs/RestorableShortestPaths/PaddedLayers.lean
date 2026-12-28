import RestorableShortestPaths.PaddedCenter

/-! # Amplification for independently sampled layers

The same centers are evaluated at all vertices within a layer. Only
independence between different layers is used. Sixteen k layers give at
least two k padded layers at every vertex except on a fraction n / 2^k
of complete random tapes.
-/

namespace RestorableShortestPaths.Schedule.Padding

variable {α : Type*} [Fintype α] [DecidableEq α]

def successful (G : Finset α) {r : Nat} (a : Fin r → α) :=
  Finset.univ.filter fun i => a i ∈ G

def few (G : Finset α) (k : Nat) := Finset.univ.filter
  (fun a : Fin (16*k) → α => (successful G a).card < 2*k)

private theorem moment_bad (G : Finset α) (r : Nat) :
    ∑ a : Fin r → α, 2^(successful G a).card =
      (Fintype.card α+G.card)^r := by
  classical
  let f (x : α) : Nat := 1 + if x ∈ G then 1 else 0
  have ha (a : Fin r → α) : 2^(successful G a).card = ∏ i, f (a i) := by
    have h (i : Fin r) : f (a i) = if a i ∈ G then 2 else 1 := by
      by_cases hm : a i ∈ G <;> simp [f,hm]
    simp only [h,← Finset.prod_filter,Finset.prod_const,successful]
  have h : ∑ x, f x = Fintype.card α + G.card := by simp [f,Finset.sum_add_distrib]
  simp only [ha,← Fintype.prod_sum,h,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem few_tail (G : Finset α) (hg : Fintype.card α ≤ 4*G.card) (k : Nat) :
    (few G k).card * 2^k ≤ (Fintype.card α)^(16*k) := by
  classical
  let N := Fintype.card α
  have hc : 4*(N+Gᶜ.card) ≤ 7*N := by
    have he := Finset.card_add_card_compl G
    dsimp [N]
    omega
  have hw : (few G k).card * 2^(14*k) ≤ (N+Gᶜ.card)^(16*k) := by
    rw [← moment_bad]
    calc
      _ = ∑ _a ∈ few G k, 2^(14*k) := by simp
      _ ≤ ∑ a ∈ few G k, 2^(successful Gᶜ a).card := by
        apply Finset.sum_le_sum
        intro a ha
        have h₁ := (Finset.mem_filter.mp ha).2
        have h₂ : (successful G a).card + (successful Gᶜ a).card = 16*k := by
          have he : successful Gᶜ a = (successful G a)ᶜ := by ext i; simp [successful]
          rw [he,Finset.card_add_card_compl,Fintype.card_fin]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hh := Nat.pow_le_pow_left hc (16*k)
  rw [Nat.mul_pow,Nat.mul_pow] at hh
  have hn : 7^(16*k)*2^k ≤ 4^(16*k)*2^(14*k) := by
    simp only [Nat.pow_mul,← Nat.mul_pow]
    apply Nat.pow_le_pow_left
    decide
  have hp : 0 < 4^(16*k)*2^(14*k) := by positivity
  apply Nat.le_of_mul_le_mul_left _ hp
  calc
    _ = 4^(16*k) * ((few G k).card*2^(14*k)) * 2^k := by ring
    _ ≤ 4^(16*k) * (N+Gᶜ.card)^(16*k) * 2^k :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hw)
    _ ≤ 7^(16*k)*N^(16*k)*2^k := Nat.mul_le_mul_right _ hh
    _ = (7^(16*k)*2^k)*N^(16*k) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hn

noncomputable def shortCover {n q : Nat} [NeZero n] (b k : Nat)
    (dist : Fin n → Fin n → Nat) : Finset (Fin (16*k) → Delays n q) := by
  classical exact Finset.univ.biUnion fun v => few (padded b (dist v)) k

theorem cover_tail {n q b : Nat} [NeZero n] (hb : 0 < b) (hq : 2*n ≤ q)
    (k : Nat) (dist : Fin n → Fin n → Nat) :
    (shortCover (q := q) b k dist).card * 2^k ≤ n*(q^n)^(16*k) := by
  classical
  calc
    _ ≤ (∑ v, (few (padded (q := q) b (dist v)) k).card)*2^k :=
      Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ v, (few (padded (q := q) b (dist v)) k).card*2^k := Finset.sum_mul ..
    _ ≤ ∑ _ : Fin n, (q^n)^(16*k) := by
      apply Finset.sum_le_sum
      intro v _
      have h := layer_fraction hb hq (dist v)
      have hc : Fintype.card (Delays n q) = q^n := by simp [Delays]
      rw [← hc] at h ⊢
      exact few_tail _ h k
    _ = _ := by simp

theorem cover_good {n q b k : Nat} [NeZero n] {dist : Fin n → Fin n → Nat}
    {a : Fin (16*k) → Delays n q} (h : a ∉ shortCover b k dist) (v : Fin n) :
    2*k ≤ (successful (padded b (dist v)) a).card := by
  classical
  by_contra! hl
  exact h (Finset.mem_biUnion.mpr ⟨v,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩⟩)

end RestorableShortestPaths.Schedule.Padding
