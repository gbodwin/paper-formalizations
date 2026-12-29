import Extension.Tables
open SimpleGraph Finset Amplification Extension
open scoped Classical
namespace Final
noncomputable section

/-- Exact lower bound only on the diagonal. -/
theorem diagonal {n : ℕ} (h : 2 ≤ n) : Input 2 0 4 n n := by
  obtain ⟨G,S,hs,lo⟩ := cliqueFamily n n h le_rfl
  exact ⟨G,S,hs,fun M hm => by simpa using lo M hm⟩

/-- With a=2, b=0, k=1 the proposed output scale is N² at every X.
Even growing X cannot work uniformly if 2LX < N. -/
theorem obstruction {N X : ℕ} {L : ℝ} (hl : 0 < L) (small : 2*L*X < N)
    (sub : Bool) (b : ℕ) : ¬ Target sub N X b ((N : ℝ)^2) L := by
  rintro ⟨G,P,hp,lo⟩
  have ht : (terminals P).card ≤ 2*X := by
    cases sub
    · simp [shape] at hp
      exact (terminal_bounds _).1.trans_eq (by rw [hp])
    · simp [shape] at hp
      obtain ⟨S,hS,rfl⟩ := hp
      rw [square,hS]; omega
  obtain ⟨M,hM,upper⟩ := exact_upper G (terminals P)
  have exactP := to_subset _ _ _ _ hM
  have low := lo M ⟨exactP.1,fun p h => (exactP.2 p h).trans (by simp)⟩
  rw [Fintype.card_fin] at upper
  have hn : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) small
  have high : (M.edgeFinset.card : ℝ) ≤ 2*X*N := by
    exact_mod_cast upper.trans (Nat.mul_le_mul_right N ht)
  have h := low.trans (mul_le_mul_of_nonneg_left high hl.le)
  nlinarith [mul_lt_mul_of_pos_right small hn]

/-- The floor in the original ownership process, when positive. -/
theorem original_bins {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y)
    (p : ℕ) (hp : 0 < p) (eq : Fintype.card Y = p) (b : ℕ)
    (hb : b = Fintype.card X / (2*p)) (pos : 0 < b) :
    let c := Fintype.card (Partition.Bin f b)
    Fintype.card X ≤ 2*(c*b) ∧ p ≤ c ∧ c < 4*p := by
  let m := Fintype.card X
  let c := Fintype.card (Partition.Bin f b)
  have loss : m ≤ c*b + p*(b-1) := by rw [← eq]; exact Partition.bin_loss f b pos
  have lower : b*(2*p) ≤ m := hb ▸ Nat.div_mul_le_self m _
  have upper : m < (b+1)*(2*p) := by rw [hb,Nat.succ_mul]; exact Nat.lt_div_mul_add (by omega)
  have h : m ≤ 2*(c*b) := by nlinarith [Nat.sub_le b 1]
  have le : p ≤ c := Nat.le_of_mul_le_mul_right (by nlinarith : p*b ≤ c*b) pos
  have few : c*b < 4*p*b := by
    have cb : c*b ≤ m := Partition.bin_le f b
    nlinarith
  exact ⟨h,le,lt_of_not_ge fun bad => few.not_ge (Nat.mul_le_mul_right _ bad)⟩

/-- No literal all-distinct first-round allocation when k ≥ 2. -/
theorem distinct_impossible {α k : ℕ} (ha : 0 < α) (hk : 2 ≤ k)
    (U : Type) [Fintype U] (cap : Fintype.card U ≤ 2*α) :
    ¬ Nonempty (Fin (2^k*α) ↪ U) := by
  rintro ⟨f⟩
  have le := (Fintype.card_le_of_injective f f.injective).trans cap
  rw [Fintype.card_fin] at le
  have h := Nat.mul_le_mul_right α (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  omega
end
end Final
