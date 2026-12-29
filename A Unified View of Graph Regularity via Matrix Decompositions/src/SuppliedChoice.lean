import Supplied18
import Size18
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Dynamic
variable {V : Type} [Fintype V] [Nonempty V] {r : ℕ}

/-- Keep the supplied model fixed. The error certificate E is independent
of the positive additive rounding tolerance δ. -/
theorem supplied_split (A : Mat V) {d : V → ℝ} (hd : ∀ i, 0 < d i)
    (C : Fin r → Cut V) (c : Fin r → ℝ) (H : Mat V) {δ K m E : ℝ}
    (hδ : 0 < δ) (hk : 0 ≤ K) (hm : 0 ≤ m)
    (he : ∀ p, H p = ∑ i, if inside (C i) p then c i else 0)
    (hc : ∀ i, |c i| * (part d C univ (i,true) * part d C univ (i,false)) ≤ K * m)
    (ha : ∀ S, |rect (A - full d H) S| ≤ E) :
    let n := Fintype.card V
    let D := grid r n K (2*δ)
    ∃ t : Tree V, Valid t ∧ nodes t = univ ∧ height t ≤ Nat.clog 2 n ∧
    (∀ u : Tree V, (candidates D u d C).card ≤ (n+1) * (D+1)^(2*r)) ∧
    ∀ (ok : ℕ → Prop) (maximise : Bool) (S : Finset V), ok S.card →
      let T := bestSide A (candidates D t d C) ok maximise
      ok T.card ∧ signed maximise (score A S) ≤ signed maximise (score A T) + (2*E + δ*m) := by
  intro n D
  obtain ⟨t,hu,hv,hh⟩ := balanced (V := V)
  refine ⟨t,hv,hu,hh,fun u => candidates_size D u d C,?_⟩
  have hD : 0 < D := by unfold D grid; omega
  have i : 4 * (r:ℝ) * Nat.clog 2 n * K ≤ D * (2*δ) := by
    apply (div_le_iff₀ (by positivity : 0 < 2*δ)).mp
    exact (Nat.le_ceil _).trans (by unfold D grid; push_cast; linarith)
  have j : 4 * (r:ℝ) * height t * K ≤ D * (2*δ) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show (height t:ℝ) ≤ Nat.clog 2 n by exact_mod_cast hh) (by positivity)) hk).trans i
  have p : 2 * r * (height t:ℝ) * (K*m) ≤ D * (δ*m) := by
    linarith only [mul_le_mul_of_nonneg_right j hm]
  exact optimize A hd t hv hu C c H he hD p hc ha

theorem fixed_loss (ε m C : ℝ) : 2*(C*ε*m)+ε*m = (2*C+1)*ε*m := by ring

theorem target_split {ε m C : ℝ} (he : 0 < ε) (hc : C < 1/2) :
    0 < (1-2*C)*ε ∧ 2*(C*ε*m) + (1-2*C)*ε*m = ε*m :=
  ⟨mul_pos (by linarith) he,by ring⟩

theorem regenerate {ε C : ℝ} (he : 0 < ε) (hc : 0 ≤ C) :
    0 < ε/(4*(C+1)) ∧ ∀ m : ℝ, 0 ≤ m → C*(ε/(4*(C+1)))*m ≤ ε*m/4 := by
  refine ⟨by positivity,fun m hm => ?_⟩
  apply le_trans (b := (C+1)*(ε/(4*(C+1)))*m)
  · gcongr; linarith
  · exact le_of_eq (by field_simp)

/-- The model-size estimate avoids n raised to an accuracy-dependent power. -/
theorem gridBound {K δ : ℝ} (n r : ℕ) :
    let a := 2 + ⌈4*(r:ℝ)*K/(2*δ)⌉₊
    (grid r n K (2*δ)+1)^(2*r) ≤ (a*(2*r))^(2*r) * (2*(n+1)) := by
  intro a
  by_cases h : r = 0
  · subst r; simp; omega
  have i := Nat.le_ceil (4*(r:ℝ)*K/(2*δ))
  let l := Nat.clog 2 n
  have le : ⌈4*(r:ℝ)*l*K/(2*δ)⌉₊ ≤ ⌈4*(r:ℝ)*K/(2*δ)⌉₊ * l := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_mul]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right i (Nat.cast_nonneg l))
  have g : grid r n K (2*δ)+1 ≤ a*(l+1) := by
    unfold grid a
    rw [mul_add,mul_one,add_mul]
    unfold l at *
    omega
  apply (Nat.pow_le_pow_left g _).trans
  apply (Learn.growth (by omega : 0 < 2*r) a l).trans
  apply Nat.mul_le_mul_left
  exact Learn.clog_bound n

end GraphRegularity.Dynamic
