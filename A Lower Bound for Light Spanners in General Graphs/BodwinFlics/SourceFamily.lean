import BodwinFlics.Regularize
import BodwinFlics.EventBounds
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! §2.1. Specialize the girth family to perfect powers. All constants
are chosen before t. The fixed ratio of the two degree bounds does
not vary with t or with the crossing-edge partition. -/
namespace BodwinFlics
open SimpleGraph VFTSpanners
attribute [local instance] Classical.propDecidable
variable {r k : ℕ}

theorem gc_density (hr : 1 ≤ r) (hg : GC r) :
    ∃ C : ℕ, 4 ≤ C ∧ ∃ t₀ : ℕ, 1 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t →
      4*(t^2*(C*t^2)^r) ≤ extremalEdges ((C*t^2)^r) (2*r) := by
  obtain ⟨A,hA,n₀,h⟩ := hg
  obtain ⟨D,hD⟩ := exists_nat_gt A
  have hd : 0 < D := by exact_mod_cast hA.trans hD
  have hd' : (1:ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D from hd)
  refine ⟨4*D,by omega,max 1 n₀,by omega,fun t ht => ?_⟩
  let d := 4*D*t^2
  let n := d^r
  have hn : n₀ ≤ n := calc
    _ ≤ t := by omega
    _ ≤ t^2 := Nat.le_self_pow (by decide) _
    _ ≤ d := Nat.le_mul_of_pos_left _ (by positivity)
    _ ≤ n := Nat.le_self_pow (by omega) d
  have hh : (d*n)^r ≤ (D*extremalEdges n (2*r))^r := by
    have hb : (n:ℝ)^(r+1) ≤ ((D:ℝ)*gamma n r)^r := by
      rw [mul_pow]
      exact (h n hn).trans (mul_le_mul_of_nonneg_right
        (hD.le.trans (le_self_pow₀ hd' (by omega))) (pow_nonneg (gamma_nonneg _ _) _))
    have hb' : n^(r+1) ≤ (D*extremalEdges n (2*r))^r := by
      unfold gamma at hb
      exact_mod_cast hb
    rw [mul_pow,show d^r = n from rfl,mul_comm n,← pow_succ]
    exact hb'
  have hle : d*n ≤ D*extremalEdges n (2*r) :=
    le_of_pow_le_pow_left₀ (by omega : r ≠ 0) (Nat.zero_le _) hh
  apply Nat.le_of_mul_le_mul_left _ hd
  change D * (4*(t^2*n)) ≤ D*extremalEdges n (2*r)
  exact (show D * (4*(t^2*n)) = d*n by unfold d; ring).le.trans hle

/-- Lemma 10 with the parameterization used for Theorem 4. The source
order is at most 5(Ct²)^r. Since every degree is at most Ct² and at
least t², the order is also bounded below by a constant times (Ct²)^r.
The last inequality is uniform in the choice of edge. -/
theorem lemma10_family (hr : 1 ≤ r) (hg : GC r) :
    ∃ C : ℕ, 4 ≤ C ∧ ∃ t₀ : ℕ, 1 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t →
      ∃ m ≤ 5*(C*t^2)^r, ∃ F : SimpleGraph (Fin m),
        (∃ b, TwoColored F b) ∧ HighGirth F (2*r+1) ∧
        (∀ u, t^2 ≤ F.degree u ∧ F.degree u ≤ C*t^2) ∧
        t^2*(C*t^2)^r ≤ F.edgeFinset.card ∧
        (C*t^2)^r ≤ C*m ∧
        (∀ {u v : Fin m} (e : F.Adj u v) (c : ℕ), 1 ≤ c →
          (cyclesThrough e (2*r+2*c)).card ≤ (C*t^2)^(2*c-1)*m) := by
  obtain ⟨C,hC,t₀,ht₀,h⟩ := gc_density hr hg
  refine ⟨C,hC,t₀,ht₀,fun t ht => ?_⟩
  have htp : 0 < t := by omega
  have ha : 2*t^2 ≤ C*t^2 := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨m,hm,F,hb,hg,hd,he⟩ := regularize hr (by positivity) ha (h t ht)
  refine ⟨m,hm,F,hb,hg,hd,he,?_,?_⟩
  · have hs : 2*F.edgeFinset.card ≤ m*(C*t^2) := by
      rw [← sum_degrees_eq_twice_card_edges]
      have hh := Finset.sum_le_sum (s := Finset.univ) (fun u _ => (hd u).2)
      simpa using hh
    apply Nat.le_of_mul_le_mul_left _ (show 0 < t^2 by positivity)
    calc
      _ ≤ F.edgeFinset.card := he
      _ ≤ m*(C*t^2) := by omega
      _ = t^2*(C*m) := by ring
  · intro u v e c hc
    have hh : HighGirth F (2*r) := fun x p hp => Nat.lt_of_succ_lt (hg x p hp)
    simpa only [Fintype.card_fin] using lemma10_edge_count hh (C*t^2) (fun i => (hd i).2) e c hc

end BodwinFlics
