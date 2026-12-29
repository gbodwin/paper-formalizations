import ReachabilityPreservers.Inflate
namespace ReachabilityPreservers.MDGC
open Finset
variable {V : Type*} [LinearOrder V] {h : ℕ} {t : Tree V} {Q : Graph V}

def strength (t : Tree V) (p : V × V) :=
  min (mass (false,p.1) t) (mass (true,p.2) t)

def total (t : Tree V) (Q : Graph V) := ∑ p ∈ Q, strength t p

def band (t : Tree V) (Q : Graph V) (j : ℕ) :=
  Q.filter fun p => 1 ≤ 2^j * strength t p

def yieldAt (t : Tree V) (Q : Graph V) (j : ℕ) : ℚ := (band t Q j).card / 2^j

def top (L : ℕ) (w : ℕ → ℚ) :=
  ((range (L+1)).filter fun j => ∀ i : Fin (L+1), w i.val ≤ w j).min' (by
    obtain ⟨j,m,u⟩ := exists_max_image (range (L+1)) w ⟨0,by simp⟩
    exact ⟨j,mem_filter.mpr ⟨m,fun i => u i.val (mem_range.mpr i.isLt)⟩⟩)

theorem top_spec (L : ℕ) (w : ℕ → ℚ) :
    top L w ≤ L ∧ ∀ i ∈ range (L+1), w i ≤ w (top L w) := by
  have h : top L w ∈ (range (L+1)).filter fun j => ∀ i : Fin (L+1), w i.val ≤ w j :=
    min'_mem _ _
  exact ⟨Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp h).1),fun i m => (mem_filter.mp h).2 ⟨i,mem_range.mp m⟩⟩

def scale (z : ℚ) (j : ℕ) : ℚ := if 1 ≤ 2^j*z then 1/2^j else 0

theorem dyadic {z : ℚ} (b : z ≤ 1) (L : ℕ) :
    z ≤ 1/2^L + 2*∑ j ∈ range (L+1), scale z j := by
  induction L with
  | zero =>
    have l : 0 ≤ scale z 0 := by unfold scale; split <;> norm_num
    simp only [pow_zero,div_one,zero_add,sum_range_one]
    linarith
  | succ L ih =>
    rw [sum_range_succ]
    have e : (1:ℚ)/2^L = 2*(1/2^(L+1)) := by rw [pow_succ]; field_simp
    by_cases u : 1 ≤ 2^(L+1)*z
    · rw [scale,ite_eq_left u]
      linarith [show 0 < (1:ℚ)/2^(L+1) by positivity]
    rw [scale,ite_eq_right u]
    have m := (lt_div_iff₀ (by positivity : 0 < (2:ℚ)^(L+1))).mpr
      (by rw [mul_comm]; exact lt_of_not_ge u : z*2^(L+1) < 1)
    have l : 0 ≤ ∑ j ∈ range (L+1), scale z j :=
      sum_nonneg fun j _ => by unfold scale; split <;> positivity
    linarith

def levels (m : ℕ) := bits (2*m)
def index (t : Tree V) (Q : Graph V) := top (levels Q.card) (yieldAt t Q)

theorem concentration (ok : Valid h t) (norm : 1 ≤ total t Q) :
    total t Q * 2^(index t Q) ≤ 4*((levels Q.card:ℚ)+1)*(band t Q (index t Q)).card := by
  let L := levels Q.card
  let j := index t Q
  have point (p) (_ : p ∈ Q) : strength t p ≤ 1/2^L +
      2*∑ i ∈ range (L+1), scale (strength t p) i :=
    dyadic ((min_le_left _ _).trans (range_spec ok _).2.1) _
  have u := sum_le_sum point
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,sum_comm] at u
  have b : (Q.card:ℚ)*(1/2^L) ≤ 1/2 := by
    have h : 2*Q.card ≤ 2^L := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
    have e : 2*(Q.card:ℚ) ≤ 2^L := by exact_mod_cast h
    rw [← mul_div_assoc,mul_one]
    apply (div_le_iff₀ (by positivity : 0 < (2:ℚ)^L)).mpr
    linarith
  have a (i) (m : i ∈ range (L+1)) :
      (∑ p ∈ Q, scale (strength t p) i) ≤ yieldAt t Q j := by
    apply le_trans _ ((top_spec L (yieldAt t Q)).2 i m)
    unfold scale
    rw [← sum_filter,sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
    exact le_rfl
  have s := sum_le_sum a
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ] at s
  change total t Q ≤ _ at u
  have c : total t Q ≤ 4*((L:ℚ)+1)*yieldAt t Q j := by linarith
  unfold yieldAt at c
  rw [← mul_div_assoc] at c
  exact (le_div_iff₀ (by positivity : 0 < (2:ℚ)^j)).mp c
end ReachabilityPreservers.MDGC
