import OnlineReachabilityPreservers.WindowPairWidths

/-! Choose one width for all vertices, charging the unused capacity. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.WindowPair
open Finset
variable {p L g m c t : ℕ} {s u : Finset (Fin p)} {a b : Fin p → ℕ}

variable {n M : ℕ}

theorem select_local (sets : Fin n → Finset (Fin p)) (A B : Fin n → Fin p → ℕ)
    (order : ∀ v, Ordered (sets v) (A v) (B v)) (hn : 0 < n)
    (dense : n ≤ M) (mass : (∑ i, (sets i).card) = M)
    (ht : 0 < t) (size : ∀ i, (sets i).card/(M/n) < 2^(t*t)) :
    ∃ W ≥ M/n, ∃ m c : Fin n → ℕ,
      M ≤ 320*t*(∑ i, m i) ∧ (∑ i, c i) ≤ 640*(∑ i, m i) ∧
      ∀ i, Pack (sets i) (A i) (B i) W (m i) (c i) := by
  let L := M/n
  let d (i : Fin n) := (sets i).card
  have pos : 0 < L := Nat.div_pos dense hn
  choose u C F cover coarseOption fineOption using fun i => widths (order i) pos ht (size i)
  have enough := sum_le_sum (s := univ) fun i _ => cover i
  rw [sum_add_distrib,← mul_sum,← mul_sum,mass] at enough
  by_cases good : M ≤ 2*(t*∑ i, F i)
  · refine ⟨L,le_rfl,F,fun i => 2*(d i/t),?_,?_,fineOption⟩
    · rw [mul_assoc]; omega
    · apply Nat.le_of_mul_le_mul_left _ ht
      rw [← mul_sum,mul_left_comm t 2,mul_left_comm t 640]
      have h : t*(∑ i, d i/t) ≤ M := by
        rw [mul_sum]
        exact (sum_le_sum fun i _ => Nat.mul_div_le (d i) t).trans_eq mass
      omega
  let D (i : Fin n) := 4*(d i+L)
  have room : (∑ i, D i) ≤ 8*M := by
    unfold D d
    rw [← mul_sum,sum_add_distrib,mass,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    have : n*L ≤ M := Nat.mul_div_le M n
    omega
  obtain ⟨j,large,fit⟩ := charged_choice u C D ht (hn.trans_le dense) (by omega) room
  refine ⟨halfSixWidth L j,halfSixWidth_ge L j,fun i => if u i = j then C i else 0,
    fun i => if u i = j then D i else 0,large,fit,?_⟩
  intro i
  by_cases e : u i = j
  · subst j
    simpa only [↓reduceIte] using coarseOption i
  simp only [e,↓reduceIte]
  exact Pack.empty ..

theorem select (sets : Fin n → Finset (Fin p)) (A B : Fin n → Fin p → ℕ)
    (order : ∀ v, Ordered (sets v) (A v) (B v)) (hn : 0 < n)
    (dense : n ≤ M) (mass : (∑ i, (sets i).card) = M)
    (ht : 0 < t) (size : p/(M/n) < 2^(t*t)) :
    ∃ W ≥ M/n, ∃ m c : Fin n → ℕ,
      M ≤ 320*t*(∑ i, m i) ∧ (∑ i, c i) ≤ 640*(∑ i, m i) ∧
      ∀ i, Pack (sets i) (A i) (B i) W (m i) (c i) := by
  refine select_local sets A B order hn dense mass ht (fun i => ?_)
  have upper : (sets i).card ≤ p := by simpa using card_le_univ (sets i)
  exact (Nat.div_le_div_right upper).trans_lt size

end OnlineReachabilityPreservers.WindowPair
