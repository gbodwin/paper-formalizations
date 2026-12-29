import Directed.Heavy
import Directed.Routing

namespace Directed
open Finset
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Existence part of v3 Lemma 9. C is a uniform upper envelope of the
hidden factor for all graph orders through N. Length excludes endpoints. -/
def Nine (N : ℕ) (C : K) : Prop :=
  ∀ (U : Type) [Fintype U] (G : U → U → Prop) (L : K),
    Fintype.card U ≤ N → 1 ≤ L → L ≤ (Fintype.card U : K) →
    ∃ Y : Finset U,
      (∀ a b, (∀ l, Simple G a b l → L ≤ (l.length : K)) →
        ∀ l, Simple G a b l → ∃ x ∈ l, x ∈ Y) ∧
      (Y.card : K)^2 ≤ ((Fintype.card U : K)/L)^3 * C^2

variable {n N : ℕ} {A W C s r : K}

theorem from_nine (h9 : Nine N C) (hc : 0 ≤ C) (hs : 0 ≤ s) (hW : W ≤ s^2) :
    UniformBound N W (C*s) := by
  classical
  intro U i G k hn hk hk1 h1 hw
  have hL : 1 ≤ 1 / k := (le_div_iff₀ hk).mpr (by simpa using hk1)
  obtain ⟨Y,hy,hsize⟩ := h9 U G (1/k) hn hL ((div_le_iff₀ hk).mpr h1)
  refine ⟨Y, cuts_simple.mpr ?_, ?_⟩
  · intro a b hf
    apply hy a b
    intro l hl
    apply (div_le_iff₀ hk).mpr
    have e := (far_simple (w := fun _ => k) (fun _ => hk.le)).mp hf l hl
    simpa only [sum_const,nsmul_eq_mul,List.toFinset_card_of_nodup hl.2.1] using e
  · let z : K := Fintype.card U * k
    have hz : 0 ≤ z := zero_le_one.trans h1
    have e : (Fintype.card U : K) / (1/k) = z := by simp [z,div_eq_mul_inv]
    rw [e] at hsize
    apply le_of_sq_le_sq _ (mul_nonneg hz (mul_nonneg hc hs))
    exact hsize.trans (calc
      z^3*C^2 = z * (z^2*C^2) := by ring
      _ ≤ s^2 * (z^2*C^2) := mul_le_mul_of_nonneg_right (hw.trans hW) (by positivity)
      _ = (z*(C*s))^2 := by ring)

def budget (n : ℕ) := 2 * (n * (2*n+1))

variable [FloorSemiring K]

theorem vertex_weight (h9 : Nine (budget n) C) (hc : 1 ≤ C) (hs : 1 ≤ s) (hW : W ≤ s^2) :
    VertexBound n W (24*C*s) := by
  intro V i G c w hn hcost hw htot
  have hC := zero_le_one.trans hc
  have hS := zero_le_one.trans hs
  have h3 : 1 ≤ 3*s := by linarith
  have hA := one_le_mul_of_one_le_of_one_le hc h3
  have hN : budget (Fintype.card V) ≤ budget n := by unfold budget; gcongr
  have hh : Nine (budget (Fintype.card V)) C :=
    fun U j H L hm => h9 U H L (hm.trans hN)
  have hT : 2 * (4 * ∑ x, w x) ≤ (3*s)^2 := by nlinarith [htot.trans hW, sq_nonneg s]
  have hu := from_nine hh hC (by positivity : 0 ≤ 3*s) hT
  have h := reduce_unit G hcost hw (by linarith : 0 ≤ 2*(C*(3*s))) (reduce_uniform hA hu)
  rwa [show 4 * (2 * (C * (3*s))) = 24*C*s by ring] at h

theorem vertex_order (h9 : Nine (budget n) C) (hc : 1 ≤ C) (hr : 1 ≤ r)
    (hn : (n : K) ≤ r^3) (W : K) : VertexBound n W (96*C*r) := by
  intro V i G c w hnv hcost hw _
  have hr0 := zero_lt_one.trans_le hr
  have hN : budget (Fintype.card V) ≤ budget n := by unfold budget; gcongr
  have hh : Nine (budget (Fintype.card V)) C :=
    fun U j H L hm => h9 U H L (hm.trans hN)
  have h2 : (Fintype.card V : K) / (2*r) ≤ r^2 := by
    rw [div_le_iff₀ (by positivity)]
    exact (Nat.cast_le.mpr hnv).trans (hn.trans (by nlinarith [show 0 ≤ r^3 by positivity]))
  obtain ⟨X,hx,hb⟩ := self_reduce G hcost hw hr (vertex_weight hh hc hr h2)
  refine ⟨X,hx,hb.trans (mul_le_mul_of_nonneg_left (max_le ?_ ?_)
    (sum_nonneg fun x _ => mul_nonneg (hcost x) (hw x)))⟩
  · nlinarith [mul_le_mul_of_nonneg_right hc hr0.le]
  · nlinarith [mul_le_mul_of_nonneg_right hc hr0.le]

variable {V : Type} [Fintype V] [LinearOrder V] {G : V → V → Prop} [DecidableRel G]
  {c w : V → K} {X : Finset V}

/-- The first argument is the only paper-specific premise. -/
theorem vertex_solver (h9 : Nine (budget (Fintype.card V)) C) (hC : 1 ≤ C)
    (hc : ∀ x, 0 ≤ c x) (hw : ∀ x, 0 ≤ w x)
    (hr : 1 ≤ r) (hn : (Fintype.card V : K) ≤ r^3)
    (hs : 0 ≤ s) (hW : ∑ x, w x ≤ s^2)
    (hX : X ∈ solve G c w) :
    Cuts G w X ∧ ∑ x ∈ X, c x ≤ bill c w * min (96*C*r) (24*C*s) := by
  obtain ⟨hx,hmin⟩ := solve_spec.mp hX
  refine ⟨hx, ?_⟩
  have h0 : 0 ≤ bill c w := sum_nonneg (fun x _ => mul_nonneg (hc x) (hw x))
  rw [mul_min_of_nonneg _ _ h0]
  apply le_min
  · obtain ⟨Y,hy,hy'⟩ := vertex_order h9 hC hr hn _ V G c w le_rfl hc hw le_rfl
    exact (hmin Y hy).trans hy'
  · by_cases h : 1 ≤ s
    · obtain ⟨Y,hy,hy'⟩ := vertex_weight h9 hC h hW V G c w le_rfl hc hw le_rfl
      exact (hmin Y hy).trans hy'
    have ht : ∑ x, w x < 1 := by nlinarith
    refine (hmin ∅ (small_total hw ht G)).trans ?_
    rw [sum_empty]
    have := zero_le_one.trans hC
    positivity

end Directed
