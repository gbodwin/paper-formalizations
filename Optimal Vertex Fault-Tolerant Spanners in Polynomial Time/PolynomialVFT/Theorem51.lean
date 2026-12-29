import PolynomialVFT.Delta
import PolynomialVFT.PrimeSearch
noncomputable section
namespace PolynomialVFT
open SimpleGraph Finset VFTSpanners
open scoped ENNReal
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V]

def precision (δ : ℝ) := ⌈1/(δ-1)⌉₊

theorem precision_bounds {δ : ℝ} (hδ : 1 < δ) :
    1 ≤ precision δ ∧ (precision δ : ℝ)+1 ≤ δ*precision δ ∧
    (precision δ : ℝ) < 1/(δ-1)+1 := by
  have hh : 0 < δ-1 := by linarith
  have hx : 0 < 1/(δ-1) := by positivity
  exact ⟨Nat.lt_ceil.mpr (by simpa using hx),by
    have hl := (div_le_iff₀ hh).mp (Nat.le_ceil (1/(δ-1)))
    unfold precision
    nlinarith,Nat.ceil_lt_add_one hx.le⟩

theorem delta_cast {δ : ℝ} {q B N c : ℕ} (hq : 0 < q) (hN : 0 < N)
    (hb : 1 ≤ B) (hd : (B : ℝ)+1 ≤ δ*B)
    (hc : B*q*c ≤ (B+1)*N) : (c : ℝ)/N ≤ δ/q := by
  have ht : (B : ℝ)*q*c ≤ (B+1)*(N : ℝ) := by exact_mod_cast hc
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < B by positivity)).mp
  nlinarith only [ht,mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) N)]

theorem num_keys {q B L p r : ℕ} [Fact p.Prime] [Fact r.Prime]
    (hl : 1 ≤ L) (hp : p ≤ 8*q*B*L) (hr : r ≤ 16*q*B*stages L) :
    Fintype.card (Keys p r) ≤ 1048576*B^4*q^4*L^2 := by
  simp only [Keys,Seeds,Fintype.card_prod,ZMod.card]
  rw [show r*(r*r) = r^3 by ring]
  apply le_trans (Nat.mul_le_mul hp (Nat.pow_le_pow_left hr 3))
  rw [mul_pow (16*q*B)]
  apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (stages_cube hl)))
  exact le_of_eq (by ring)

variable [Fintype V]

omit [DecidableEq V] in
/-- Theorem 5.1, finite structural statement, allowing an additive one in
the bucket bound for q > n. All maps are given by the formula deltaHash.
Keys are sampled uniformly and kept as indices even if maps coincide. -/
theorem theorem51 (rank : V ≃ Fin (Fintype.card V)) (δ : ℝ) (hδ : 1 < δ)
    (q : ℕ) [NeZero q] :
    ∃ (p r : ℕ) (hp : p.Prime) (hr : r.Prime),
      let _ : Fact p.Prime := ⟨hp⟩
      let _ : Fact r.Prime := ⟨hr⟩
      ∃ (hg : Fintype.card V/q+1 ≤ p^depth V) (ht : p ≤ r^stages (depth V)),
      let h := deltaHash (q := q) rank (residueCode hr.pos ht) (digitCode hp.pos hg)
      p = (search (4*q*precision δ*depth V)).1 ∧ r = (search (8*q*precision δ*stages (depth V))).1 ∧
      p ≤ 8*q*precision δ*depth V ∧ r ≤ 16*q*precision δ*stages (depth V) ∧
      Fintype.card (Keys p r) ≤ 1048576*(precision δ)^4*q^4*(depth V)^2 ∧
      (∀ u v, u ≠ v →
        (count (fun j => h j u = h j v) : ℝ)/Fintype.card (Keys p r) ≤ δ/q) ∧
      (∀ j y, count (fun x => h j x = y) ≤ Fintype.card V/q + 1) ∧
      (q ≤ Fintype.card V → Balanced h q) := by
  let B := precision δ
  let L := depth V
  have hL : 1 ≤ L := by unfold L depth; omega
  have hd : 1 ≤ stages L := by unfold stages; omega
  have hB : 1 ≤ B := (precision_bounds hδ).1
  have hq := NeZero.pos q
  obtain ⟨p,hp,hp0,hp1,ep⟩ := prime_choice (4*q*B*L) (by positivity)
  obtain ⟨r,hr,hr0,hr1,er⟩ := prime_choice (8*q*B*stages L) (by positivity)
  have : Fact p.Prime := ⟨hp⟩
  have : Fact r.Prime := ⟨hr⟩
  have hg : Fintype.card V/q+1 ≤ p^depth V := by

    apply le_trans _ (Nat.pow_le_pow_left hp.two_le _)
    exact (Nat.succ_le_succ (Nat.div_le_self _ _)).trans (Nat.lt_pow_succ_log_self (by decide) _)
  have hp' : p ≤ 8*q*B*L := by nlinarith only [hp1]
  have hr' : r ≤ 16*q*B*stages L := by nlinarith only [hr1]
  have ht := stage_room hr.two_le hp' ((Nat.le_mul_of_pos_right _ hd).trans hr0.le)
  refine ⟨p,r,hp,hr,hg,ht,ep,er,hp',hr',num_keys hL hp' hr',?_,?_,?_⟩
  · intro u v hn
    exact delta_cast hq Fintype.card_pos hB (precision_bounds hδ).2.1
      (delta_collision rank _ _ hp0.le hr0.le hd u v hn)
  · intro j y
    exact delta_bucket _ _ _ j y
  · intro hn j y
    have hb := delta_bucket (q := q) rank (residueCode hr.pos ht) (digitCode hp.pos hg) j y
    exact (Nat.mul_le_mul_left _ hb).trans (by nlinarith [Nat.mul_div_le (Fintype.card V) q])

/-- No uniform purely multiplicative bound can cover all n,q. In particular,
the singleton input already forces a bucket of cardinality 1 for every seed. -/
theorem no_uniform {R : Type} [Fintype R] (C : ℕ) (hC : C < Fintype.card R)
    (g : Unit → R) :
    ∃ y, C*Fintype.card Unit < Fintype.card R * count (fun x => g x = y) := by
  refine ⟨g (),?_⟩
  have hh : count (fun x => g x = g ()) = 1 := by simp [count]
  rw [hh]; simpa using hC
end PolynomialVFT
