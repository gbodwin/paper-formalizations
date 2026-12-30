import Hierarchy.Construct
import Hierarchy.Scale
set_option autoImplicit false
namespace Hierarchy.Upper
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {G : Graph V} {E D : Edges V}
variable {A B : Set V} {x y z : V} {n γ i : ℕ}

open Fintype
variable {K R : ℕ}

def quota (n R : ℕ) (Z : ℝ) : ℕ → ℝ
  | 0 => n
  | i+1 => (quota n R Z i)^2 * factor R i / Z

theorem pick (G : Graph V) (T : Finset V) {u v Z : ℝ} {w : ℕ}
    (hT : (T.card:ℝ) ≤ u) (hz : 0 < Z)
    (step : v = u^2*w/Z) :
    ∃ U : Finset V, U ⊆ T ∧ (U.card:ℝ) ≤ v ∧
      (pairs G T U).card*w ≤ ⌊Z⌋₊ ∧ (v ≤ 1 → U = ∅) := by
  have hv : 0 ≤ v := by rw [step]; positivity
  let m := if v ≤ 1 then 0 else ⌊v⌋₊
  have hm : (m : ℝ) ≤ v := by unfold m; split; simpa; exact Nat.floor_le hv
  have hl : v ≤ (m : ℝ)+1 := by
    unfold m
    split
    · simpa
    · exact (Nat.lt_floor_add_one v).le
  obtain ⟨U,h,k,g⟩ := Sampling.select G T m
  refine ⟨U,h,(Nat.cast_le.mpr k).trans hm,Nat.le_floor ?_,?_⟩
  · have hg : ((pairs G T U).card:ℝ)*((m:ℝ)+1) ≤ (T.card:ℝ)^2 := by exact_mod_cast g
    have he := (div_le_iff₀ hz).mp (step ▸ hl : u^2*w/Z ≤ (m:ℝ)+1)
    push_cast
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < m+1 by positivity)
    calc
      _ = (pairs G T U).card*((m:ℝ)+1)*w := by ring
      _ ≤ u^2 * w := mul_le_mul_of_nonneg_right (hg.trans (pow_le_pow_left₀
          (by positivity) hT _)) (by positivity)
      _ ≤ _ := by linarith
  · intro h
    simp [m,h] at k
    exact k

theorem schedule (G : Graph V) {Z : ℝ} (hz : 0 < Z) (last : quota (card V) R Z (K+1) ≤ 1) :
    ∃ A : ℕ → Set V, A 0 = Set.univ ∧ A (K+1) = ∅ ∧
      ∀ i, i ≤ K → (pairs G (A i) (A (i+1))).card * factor R i ≤ ⌊Z⌋₊ := by
  let q := quota (card V) R Z
  let Pool (i : ℕ) := {T : Finset V // (T.card:ℝ) ≤ q i}
  have take (i : ℕ) (T : Pool i) : ∃ U : Pool (i+1),
      (pairs G T.val U.val).card * factor R i ≤ ⌊Z⌋₊ ∧ (q (i+1) ≤ 1 → U.val = ∅) := by
    obtain ⟨U,_,h,g,e⟩ := pick G T.val T.property hz (w := factor R i)
      (v := q (i+1)) (by simp [q,quota])
    exact ⟨⟨U,h⟩,g,e⟩
  choose next step using take
  let start : Pool 0 := ⟨Finset.univ,by simp [q,quota]⟩
  let T (i : ℕ) : Pool i := Nat.rec (motive := Pool) start next i
  have he : (T (K+1)).val = ∅ := (step K (T K)).2 last
  refine ⟨fun i => ↑(T i).val,?_,by simp [he],fun i _ => (step i (T i)).1⟩
  exact Finset.coe_univ

def numerator (K : ℕ) := 3*2^(K-1)-(K+2)
def denominator (K : ℕ) := 2^(K+1)-1

theorem growth (K : ℕ) (hk : 1 ≤ K) : K+2 ≤ 3*2^(K-1) := by
  induction K, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [show k+1-1 = k-1+1 by omega, pow_succ]; omega

theorem num_step (hk : 1 ≤ K) : numerator (K+1) = 2*numerator K + (K+1) := by
  unfold numerator
  rw [show K+1-1 = K-1+1 by omega,pow_succ]
  have := growth K hk
  omega

theorem den_step (K : ℕ) : denominator (K+1) = 2*denominator K + 1 := by
  unfold denominator
  rw [pow_succ 2 (K+1)]
  have : 0 < 2^(K+1) := by positivity
  omega

theorem balance (hk : 1 ≤ K) (n R : ℕ) {Z : ℝ} (hz : 0 < Z) :
    quota n R Z (K+1)*Z^denominator K =
      (n:ℝ)^(2^(K+1):ℕ) * ((R:ℝ)+4)^numerator K := by
  induction K, hk using Nat.le_induction with
  | base =>
    norm_num [quota,factor,denominator,numerator]
    field_simp
  | succ k hk ih =>
    rw [quota, den_step,num_step hk,factor]
    simp only [show ¬ k+1 ≤ 1 by omega,↓reduceIte]
    rw [pow_add Z, pow_one, pow_mul', pow_add ((R:ℝ)+4),pow_mul' ((R:ℝ)+4),
      pow_succ 2 (k+1), pow_mul (n:ℝ)]
    push_cast
    field_simp
    rw [← mul_pow,ih,mul_pow]

end
end Hierarchy.Upper
