import GraphRegularity.Collision
open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace GraphRegularity.Words
variable {V : Type} [Fintype V]

def light (d : V → ℝ) (v : V) : Bool :=
  decide (Fintype.card V * d v ≤ 4 * mass d)

def heavy (d : V → ℝ) (v : V) : ℝ := if light d v then 0 else 1

theorem light_mass (A : Mat V) {d : V → ℝ} (hd : ∀ v, 0 < d v)
    (hs : ∀ p, A p.swap = A p) (hn : ∀ p, 0 ≤ A p)
    (t : ℝ) (ht : 0 < t) (hreg : ∀ v, degree A v = t) :
    total A / 2 ≤ rect A (light d,light d) := by
  cases isEmpty_or_nonempty V with
  | inl h => simp [rect,total]
  | inr h =>
    have hm : 0 < mass d := sum_pos (fun v _ => hd v) univ_nonempty
    have hh : 4 * (∑ v, heavy d v) ≤ (Fintype.card V:ℝ) := by
      apply le_of_mul_le_mul_right _ hm
      rw [mul_sum,sum_mul]
      change _ ≤ (Fintype.card V:ℝ) * ∑ v, d v
      rw [mul_sum]
      apply sum_le_sum
      intro v _
      unfold heavy light
      split
      next => simp; exact mul_nonneg (by positivity) (hd v).le
      next h =>
        simp only [decide_eq_true_eq,not_le] at h
        simpa using h.le
    have hs1 : (∑ p, A p * heavy d p.1) = (∑ v, heavy d v) * t := by
      rw [Fintype.sum_prod_type,sum_mul]
      apply sum_congr rfl
      intro v _
      change (∑ y, A (v,y) * heavy d v) = _
      rw [← sum_mul,mul_comm]
      exact congrArg (heavy d v * ·) (hreg v)
    have hs2 : (∑ p, A p * heavy d p.2) = (∑ v, heavy d v) * t := by
      rw [← hs1]
      apply Fintype.sum_equiv (Equiv.prodComm V V)
      intro p
      change A p * heavy d p.2 = A p.swap * heavy d p.2
      rw [hs]
    have he : total A - rect A (light d,light d) ≤
        (∑ p, A p * heavy d p.1) + (∑ p, A p * heavy d p.2) := by
      rw [total,rect,← sum_sub_distrib,← sum_add_distrib]
      apply sum_le_sum
      intro p _
      cases h1 : light d p.1 <;> cases h2 : light d p.2 <;>
        simp [heavy,inside,h1,h2,hn p]
    have ht' : total A = (Fintype.card V:ℝ) * t := by
      rw [← mass_degree,mass]
      simp [hreg]
    rw [hs1,hs2] at he
    nlinarith only [mul_le_mul_of_nonneg_right hh ht.le,ht',he]

variable {k q : ℕ} {d : Word k q → ℝ}

def probe (d : Word k q → ℝ) : Vec (Word k q × Word k q) :=
  WithLp.toLp 2 fun p => if inside (light d,light d) p then stat p * root d p else 0

theorem norm_probe (hd : ∀ v, 0 < d v) (hq : 1 < (q:ℝ)) :
    ‖probe d‖ ≤ 4 * mass d * Real.sqrt (k * (q-1:ℝ)) := by
  let N : ℝ := Fintype.card (Word k q)
  have hn : 0 < N := by
    unfold N Word
    simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
    exact pow_pos (by linarith) _
  have hm := mass_nn hd
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
  apply le_of_mul_le_mul_left _ (pow_pos hn 2)
  rw [EuclideanSpace.real_norm_sq_eq,mul_sum,mul_pow (4 * mass d),
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (by linarith))]
  calc
    _ ≤ ∑ p : Word k q × Word k q, (4 * mass d)^2 * stat p^2 := by
      apply sum_le_sum
      intro p _
      change N^2 * (if inside (light d,light d) p then stat p * root d p else 0)^2 ≤ _
      split
      next h =>
        simp only [inside,Bool.and_eq_true,light,decide_eq_true_eq] at h
        rw [mul_pow, root_sq hd]
        have hb : (N*d p.1)*(N*d p.2) ≤ (4*mass d)^2 := by
          rw [sq]
          exact mul_le_mul h.1 h.2 (mul_pos hn (hd _)).le (by positivity)
        apply le_trans _ (mul_le_mul_of_nonneg_right hb (sq_nonneg (stat p)))
        exact le_of_eq (by ring)
      next => simp; positivity
    _ = _ := by
      rw [← mul_sum, variance]
      unfold N
      ring

theorem probe_input (hd : ∀ v, 0 < d v) (hq : 1 < (q:ℝ)) :
    k * (total (adj k q) / 2) ≤ ⟪input (adj k q) d,probe d⟫ := by
  have hl := light_mass (adj k q) hd symmetric
    (fun p => by rcases binary p with h|h <;> simp [h])
    _ (pow_pos (sub_pos.mpr hq) k) regular
  apply (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg k)).trans
  rw [rect,mul_sum,PiLp.inner_apply]
  apply sum_le_sum
  intro p _
  rw [Real.inner_apply]
  change k * (if inside (light d,light d) p then adj k q p else 0) ≤
    (adj k q p / root d p) * (if inside (light d,light d) p then stat p * root d p else 0)
  split
  next =>
    by_cases h : ∃ i, p.1 i = p.2 i
    · obtain ⟨i,hi⟩ := h
      have he : adj k q p = 0 := prod_eq_zero (mem_univ i) (by simp [link,hi])
      simp [he]
    · push Not at h
      have ht : stat p = k := by simp [stat,center,h]
      rw [ht]
      have hp := root_pos hd p
      field_simp
      exact le_rfl
  next => simp

end GraphRegularity.Words
