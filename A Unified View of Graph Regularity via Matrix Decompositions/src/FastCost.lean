import FastRecord
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Algorithmic.Fast
open Quad GraphRegularity.Dynamic
variable {V : Type} [Fintype V] [Nonempty V]

def exponent (c q : ℕ) := 4*(c*q^2)*(1 + Nat.clog 2 c + 2 * Nat.clog 2 q)

theorem exponential {r c q : ℕ} (h : r ≤ c*q^2) :
    (2*r*(2*r))^(2*r) ≤ 2^exponent c q := by
  let l := 1 + Nat.clog 2 c + 2 * Nat.clog 2 q
  have u : 2*r ≤ 2^l := by
    unfold l
    rw [pow_add,pow_add,pow_one,mul_comm 2 (Nat.clog 2 q),pow_mul,mul_assoc]
    exact Nat.mul_le_mul_left _ (h.trans
      (Nat.mul_le_mul (Nat.le_pow_clog (by decide) c)
        (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) q) 2)))
  apply (Nat.pow_le_pow_left (Nat.mul_le_mul u u) (2*r)).trans
  rw [← pow_add,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  change _ ≤ 4*(c*q^2)*l
  exact le_trans (le_of_eq (show (l+l)*(2*r) = 4*r*l by ring))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h))

def Cap (result : Option (Output V)) (c q : ℕ) : Prop :=
  match result with
  | some D => 0 < D.len ∧ D.len ≤ c*q^2 ∧
      ∀ u v, (table D u).card * (table D v).card ≤
        2^(4*exponent c q) + (2*(Fintype.card V+1)^2)^4
  | none => Fintype.card V < c*q^2 ∧ (univ : Finset (Finset V)).card ≤ 2^(c*q^2)

theorem table_cap {D : Output V} {c q : ℕ} (hr : 0 < D.len) (hs : D.len ≤ c*q^2) :
    Cap (some D) c q := by
  let E := exponent c q
  let N := 2*(Fintype.card V+1)^2
  have b (t) : (table D t).card ≤ 2^E * N := by
    apply (Learn.bounded_states hr D.e D.mask t).trans
    apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (exponential hs)))
    unfold E N
    exact le_of_eq (by ring)
  refine ⟨hr,hs,fun u v => ?_⟩
  apply (Nat.mul_le_mul (b u) (b v)).trans
  change _ ≤ 2^(4*E) + N^4
  rw [mul_comm 4 E,pow_mul]
  have core (x y : ℕ) : x*y*(x*y) ≤ x^4+y^4 := by
    rcases le_total x y with t|t
    · have l := Nat.mul_le_mul_right y t
      exact (Nat.mul_le_mul l l).trans (le_trans (le_of_eq (show y*y*(y*y) = y^4 by ring)) (Nat.le_add_left _ _))
    · have l := Nat.mul_le_mul_left x t
      exact (Nat.mul_le_mul l l).trans (le_trans (le_of_eq (show x*x*(x*x) = x^4 by ring)) (Nat.le_add_right _ _))
  exact core _ _

def factor (κ a : ℕ) := 4 * (L κ)^2 * a^2
def tol (κ : ℕ) (ε w : ℝ) := ε*w/(2*(4*κ+1))

theorem enough {ε : ℝ} {a s : ℕ} (he : 0 < ε) (hu : ε ≤ 1)
    (hs : 9*(a:ℝ)^2 / ε^2 ≤ s) : Calibrated.budget a ⌈2/ε⌉₊ ≤ s := by
  have hb : (⌈2/ε⌉₊:ℝ) ≤ 3/ε := by
    apply (Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ 2/ε)).le.trans
    field_simp
    linarith
  have le := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb 2)
    (sq_nonneg (a:ℝ))
  have e : (a:ℝ)^2 * (3/ε)^2 = 9*a^2/ε^2 := by ring
  rw [e] at le
  unfold Calibrated.budget
  rw [mul_pow]
  exact_mod_cast le.trans hs

theorem cap {A : Mat V} {Q : Mat V → Cut V} {κ s a q : ℕ} {C ε w : ℝ}
    (vec : ∀ M : Mat V, VectorEstimate M) (hk : 0 < κ) (hq : Oracle.Guarantee Q κ)
    (hw : 0 < w) (he : 0 < ε) (ha : 0 < a) (hc : 2*C*(4*κ+1) ≤ a)
    (den : 2/ε ≤ q) (hs : Calibrated.budget a q ≤ s)
    (pr : ∃ d, Pseudo A d s (C*w)) :
    Cap (initial A (tol κ ε w) Q κ) (factor κ a) q := by
  obtain ⟨d,hd⟩ := pr
  have hq' : 0 < q := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) den)
  have hp : 0 < Calibrated.budget a q := by unfold Calibrated.budget; positivity
  have ht : 0 < tol κ ε w := by unfold tol; positivity
  have slope : C*w ≤ Real.sqrt (Calibrated.budget a q) * tol κ ε w / 2 := by
    have de := (div_le_iff₀ he).mp den
    have h := mul_le_mul_of_nonneg_left de (Nat.cast_nonneg a)
    unfold Calibrated.budget tol
    push_cast
    rw [Real.sqrt_sq (by positivity)]
    field_simp
    linarith only [h,hc]
  have len := short_list vec hk hq ht hp (pseudo_mono A hd hs) slope
  rw [show 4*L κ^2*Calibrated.budget a q = factor κ a*q^2 by
    unfold Calibrated.budget factor; ring] at len
  have hr := fast_record A _ Q κ ht
  cases e : initial A (tol κ ε w) Q κ <;> rw [e] at hr
  · have gt : Fintype.card V < factor κ a * q^2 := by
      rcases hr with h|h
      · exact h.trans_le len
      · rw [h]
        have big : 0 < (L κ)^2 * a^2 * q^2 := by unfold L H; positivity
        unfold factor
        rw [mul_assoc 4,mul_assoc 4]
        omega
    exact ⟨gt,by rw [card_univ,Fintype.card_finset]; exact Nat.pow_le_pow_right (by decide) gt.le⟩
  · rw [hr.1]
    exact table_cap (Quad.output A ht hq).2.1 len

end GraphRegularity.Algorithmic.Fast
