import FixedStretch.Patches
namespace FixedStretch.Transfer
open Finset Grouping Rectangle

theorem progress {a r M m z v : ℕ} (hr : 0 < r)
    (h : m*(r*M) ≤ a*(z*(r*M)+m*(r*M/(4*a))+(1+2*r*11)*v)) :
    m ≤ 4*a*z ∨ m*M ≤ 64*a*v := by
  by_cases he : m ≤ 4*a*z
  · exact Or.inl he
  right
  have h₁ : 4*a*(z*(r*M)) ≤ m*(r*M) := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (le_of_not_ge he)
  have h₂ : 4*a*(m*(r*M/(4*a))) ≤ m*(r*M) := by
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
  have h₃ := Nat.mul_le_mul_right (a*v) (show 1+2*r*11 ≤ 23*r by omega)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*r by positivity)
  nlinarith only [h,h₁,h₂,h₃,Nat.zero_le (r*a*v)]

variable {Y X I : Type} [DecidableEq Y] [DecidableEq X] [Fintype I]
attribute [local instance] Classical.propDecidable

/-- A public set F of positive positions either certifies a constant
fraction of absences or preserves density at the next smaller degree scale. -/
theorem round (s : Stage Y X I) (P H : Finset X) (a r M : ℕ)
    (ha : 0 < a) (hr : 0 < r) (hm : 0 < M) (hd : 8*a ≤ r*M)
    (dense : P.card*(r*M) ≤ a*s.pool.card)
    (hp : ∀ y ∈ s.pool, s.role y ∈ P)
    (deg : ∀ x, (s.pool.filter fun y => s.role y = x).card ≤ r*M)
    (hl : ∀ y ∈ s.pool, (univ.filter fun i => y ∈ s.cell i).card ≤ 11)
    (hb : ∀ i, (s.pool ∩ s.cell i).card ≤ r*s.cap i)
    (h : ∀ x i, 2*((s.pool.filter fun y => s.role y = x) ∩ s.cell i).card ≤ s.cap i)
    (total : ∃ i, s.pool ⊆ s.cell i ∧ s.cap i = P.card*M) :
    ∃ F ⊆ P, F ⊆ H ∧ r*F.card ≤ 8*a*P.card ∧
      let U := run s P.toList ∅ F
      let Z := heavy s P (r*M/(4*a)) U
      U ⊆ s.pool ∧ ok s U ∧ (∀ y ∈ U, s.role y ∈ F) ∧ Disjoint Z H ∧
      (P.card ≤ 4*a*Z.card ∨ P.card*M ≤ 64*a*U.card) := by
  let t := r*M/(4*a)
  have ht : 0 < t := Nat.div_pos (by omega) (by omega)
  obtain ⟨F,hpF,hF,hcs,hu,hok,hrole,hz,hc⟩ := transfer s P H t (r*M) 11 r
    (P.card*M) ht hp deg hl hb h total
  refine ⟨F,hpF,hF,?_,hu,hok,hrole,hz,
    progress hr (dense.trans (Nat.mul_le_mul_left a hc))⟩
  have het : r*M ≤ 8*a*t := by
    have h₁ : r*M < (t+1)*(4*a) := by rw [mul_comm (t+1)]; exact Nat.lt_mul_div_succ _ (by omega)
    nlinarith
  apply Nat.le_of_mul_le_mul_right _ hm
  calc
    _ = r*M*F.card := by ring
    _ ≤ 8*a*t*F.card := Nat.mul_le_mul_right _ het
    _ = 8*a*(t*F.card) := by ring
    _ ≤ 8*a*(P.card*M) := Nat.mul_le_mul_left _ hcs
    _ = _ := by ring

omit [DecidableEq X] in
theorem entropy (P : Finset X) (a r L : ℕ) (hr : 0 < r)
    (h₁ : 2*L ≤ 2^width r) (h₂ : width r*L*(8*a) ≤ r) :
    let W := P.powerset.filter fun F => r*F.card ≤ 8*a*P.card
    W.card^L ≤ 2^(2*P.card) := by
  classical
  let W := P.powerset.filter fun F => r*F.card ≤ 8*a*P.card
  let b := 2^width r
  let m := P.card
  let j := min m (8*a*m/r)
  have hj : j ≤ m := min_le_left _ _
  have hb : 0 < b := by unfold b; positivity
  have hbase : W.card*b^(m-j) ≤ (1+b)^m := by
    unfold m
    rw [← prod_const (s := P) (1+b),prod_add (fun _ => 1) (fun _ => b)]
    calc
      _ = ∑ _ ∈ W, b^(P.card-j) := by simp
      _ ≤ ∑ F ∈ W, (∏ _ ∈ F, (1:ℕ)) * ∏ _ ∈ P \ F, b := by
        apply sum_le_sum
        intro F hF
        obtain ⟨hp,hc⟩ := mem_filter.mp hF
        have hs := mem_powerset.mp hp
        rw [prod_const,one_pow,one_mul,prod_const,card_sdiff_of_subset hs]
        apply Nat.pow_le_pow_right hb
        apply Nat.sub_le_sub_left
        exact le_min (card_le_card hs) ((Nat.le_div_iff_mul_le hr).mpr (by
          rw [mul_comm]; exact hc))
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  have hsmall : b^(j*L) ≤ 2^m := by
    unfold b
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    apply Nat.le_of_mul_le_mul_right _ hr
    have h₃ : j*r ≤ 8*a*m := (Nat.le_div_iff_mul_le hr).mp (min_le_right _ _)
    calc
      _ = width r*L*(j*r) := by ring
      _ ≤ width r*L*(8*a*m) := Nat.mul_le_mul_left _ h₃
      _ = width r*L*(8*a)*m := by ring
      _ ≤ r*m := Nat.mul_le_mul_right _ h₂
      _ = m*r := mul_comm _ _
  have hlarge : W.card^L*b^((m-j)*L) ≤ 2^m*b^(m*L) := by
    calc
      _ = (W.card*b^(m-j))^L := by rw [mul_pow,← pow_mul b (m-j) L]
      _ ≤ ((1+b)^m)^L := Nat.pow_le_pow_left hbase _
      _ = ((1+b)^L)^m := by rw [← pow_mul,← pow_mul,mul_comm m]
      _ ≤ (2*b^L)^m := Nat.pow_le_pow_left (factor b L h₁) _
      _ = _ := by rw [mul_pow,← pow_mul,mul_comm L]
  rw [show m*L = j*L+(m-j)*L by rw [← add_mul, Nat.add_sub_of_le hj],pow_add,
    ← mul_assoc (2^m)] at hlarge
  apply (Nat.le_of_mul_le_mul_right hlarge (by positivity)).trans
  simpa [two_mul,pow_add,m] using Nat.mul_le_mul_left (2^m) hsmall
end FixedStretch.Transfer
