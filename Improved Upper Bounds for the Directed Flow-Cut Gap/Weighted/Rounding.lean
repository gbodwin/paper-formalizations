import Weighted.Envelope
namespace Directed.Weighted
open Finset
variable {V E K : Type} [Fintype V] [LinearOrder V] [Fintype E]
 [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]
 {r s : K} {n : ℕ} (G : V → V → Prop) [DecidableRel G] (g : Edge.Graph V E)

def edge (c w : E → K) (C : ℕ) := edgeAt g (width (Fintype.card V)) c w C

def Quality {I : Type} [Fintype I] (n : ℕ) (c w : I → K) (r s : K) (X : Finset I) :=
  ∑ x ∈ X, c x ≤ bill c w * (allowance n * min r s)

theorem vertex_main {c w : V → K} (C : ℕ) (hn : 1 ≤ Fintype.card V)
    (hc : ∀ i, 0 ≤ c i) (hw : ∀ i, 0 ≤ w i) (hr : 1 ≤ r) (hi : (Fintype.card V:K) ≤ r^3)
    (hs : 0 ≤ s) (hW : ∑ i, w i ≤ s^2) :
    let n := Fintype.card V
    Good C n (bound n) (vertex G c w C) (Cuts G w) (Quality n c w r s) := by
  intro n
  have u : budget n ≤ bound n := by
    unfold bound budget
    have := expansion n
    gcongr
  apply (vertex_spec G C (fits n) hn le_rfl u hc hw hr hi hs hW).weaken
  intro X a
  have nn : 0 ≤ bill c w := sum_nonneg fun x _ => mul_nonneg (hc x) (hw x)
  have z : 96*price n ≤ allowance n := by unfold allowance; nlinarith
  refine a.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_
    (le_min (by linarith) hs)) nn)
  exact_mod_cast z

theorem edge_main {c w : E → K} (C : ℕ) (hn : 1 ≤ Fintype.card V)
    (hc : ∀ i, 0 ≤ c i) (hw : ∀ i, 0 ≤ w i) (hr : 1 ≤ r) (hi : (Fintype.card V:K) ≤ r^3)
    (hs : 0 ≤ s) (hW : ∑ i, w i ≤ s^2) :
    let n := Fintype.card V
    Good C n (bound n) (edge g c w C) (Edge.Cuts g w) (Quality n c w r s) := by
  intro n
  let z : K := (width n:K)+2
  have z2 : 2 ≤ z := by unfold z; simp
  have z1 : 1 ≤ z := by linarith
  have u : (expand n:K) ≤ (r*z)^3 := by
    rw [show expand n = n*(width n+2) by unfold expand Edge.order; ring,mul_pow]
    push_cast
    exact mul_le_mul hi (le_self_pow₀ z1 (by decide)) (by linarith : 0 ≤ z)
      (zero_le_one.trans (one_le_pow₀ hr))
  apply (edgeAt_spec g (width n) C (fits n) hn (width_le n) le_rfl hc hw
    (one_le_mul_of_one_le_of_one_le hr z1) u hs hW).weaken
  intro X a
  have nn : 0 ≤ bill c w := sum_nonneg fun i _ => mul_nonneg (hc i) (hw i)
  have l : min (r*z) (2*s) ≤ z*min r s := by
    rw [mul_min_of_nonneg _ _ (by linarith : 0 ≤ z)]
    exact min_le_min (le_of_eq (mul_comm _ _)) (mul_le_mul_of_nonneg_right z2 hs)
  refine a.trans (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left l (by positivity : (0:K) ≤ 384*price n)).trans_eq ?_) nn)
  unfold allowance z
  push_cast
  ring

theorem polynomial_order (n : ℕ) (h : 6 ≤ n) : bound n ≤ n^9 :=
  (budget_high _ (h.trans (expansion n))).trans
    ((Nat.pow_le_pow_left (high n h) 3).trans_eq (by rw [← pow_mul]))
end Directed.Weighted
