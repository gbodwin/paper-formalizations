import Selector
open Finset
namespace GraphRegularity.OneSide
open Search
variable {n k : ℕ}

def absolutePair (A : Fin n × Fin n → ℚ) (d : Fin n → ℚ) (g : Fin n → Fin k) : Pair n :=
  let p := selectPair A d g
  let q := selectPair (-A) d g
  if |key (num A) d p| < |key (num A) d q| then q else p

theorem abs_key (A : Fin n × Fin n → ℚ) (d : Fin n → ℚ) (p q : Pair n)
    (hp : 0 < den d p) (hq : 0 < den d q)
    (h : |key (num A) d p| ≤ |key (num A) d q|) :
    |ratio (num A) d p| ≤ |ratio (num A) d q| := by
  have hh := Rat.cast_le (K := ℝ) |>.mpr h
  rw [Rat.cast_abs,Rat.cast_abs,key_eq _ d p hp,key_eq _ d q hq,abs_mul,abs_mul,
    abs_abs,abs_abs] at hh
  nlinarith [abs_nonneg (ratio (num A) d q)]

theorem absolute_exact {A : Fin n × Fin n → ℚ} {d : Fin n → ℚ} {g : Fin n → Fin k}
    (hd : ∀ i, 0 ≤ d i) (h : 0 < ∑ i, d i) (hg : Groups A d g) :
    0 < den d (absolutePair A d g) ∧
    ∀ C, 0 < den d C → |ratio (num A) d C| ≤ |ratio (num A) d (absolutePair A d g)| := by
  have hm : Groups (-A) d g := by
    intro i j hij
    obtain ⟨c,hc,he,ha⟩ := hg i j hij
    exact ⟨c,hc,he,fun l => by simp [ha]⟩
  have hp := exact_profiles hd h hg
  have hq := exact_profiles hd h hm
  let p := selectPair A d g
  let q := selectPair (-A) d g
  have aux (C : Pair n) : ratio (num (-A)) d C = -ratio (num A) d C := by
    have e : num (-A) C = -num A C := by
      rw [num,num,← sum_neg_distrib]
      apply sum_congr rfl
      intro i _
      split <;> rfl
    rw [ratio,ratio,e,Rat.cast_neg,neg_div]
  have bound (C : Pair n) (hC : 0 < den d C) :
      |ratio (num A) d C| ≤ max |ratio (num A) d p| |ratio (num A) d q| := by
    apply abs_le'.mpr
    refine ⟨le_max_of_le_left ((hp.2 C hC).trans (le_abs_self _)),?_⟩
    have hs := hq.2 C hC
    rw [aux,aux] at hs
    exact le_max_of_le_right (hs.trans (neg_le_abs _))
  change 0 < den d (if |key (num A) d p| < |key (num A) d q| then q else p) ∧ _
  unfold absolutePair
  dsimp only
  split
  next hl =>
    exact ⟨hq.1,fun C hc => (bound C hc).trans
      (max_le (abs_key _ _ _ _ hp.1 hq.1 hl.le) le_rfl)⟩
  next hl =>
    exact ⟨hp.1,fun C hc => (bound C hc).trans
      (max_le le_rfl (abs_key _ _ _ _ hq.1 hp.1 (le_of_not_gt hl)))⟩

end GraphRegularity.OneSide
