import Weighted.Port
namespace Directed.Weighted
open Finset Edge
variable {V E K : Type} [Fintype V] [Fintype E] [LinearOrder V]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]
  {s r : K} {n N A : ℕ} (g : Graph V E) {c w : E → K}

def edgeAt (k : ℕ) (c w : E → K) (C : ℕ) : Plan (Finset E) :=
  let p := portsFor g k (fun e => min (w e) 1)
  letI := portOrder (V:=V) k
  letI := decideArc p
  (vertex p.arc (p.price c) (p.live (levels V K k)) C).map p.selected

theorem edgeAt_spec (k C : ℕ) (capA : Cap N A) (hn : 1 ≤ Fintype.card V)
    (hk : 2*Fintype.card V ≤ 2^k) (up : budget (Edge.order (Fintype.card V) k) ≤ N)
    (hc : ∀ e, 0 ≤ c e) (hw : ∀ e, 0 ≤ w e)
    (hr : 1 ≤ r) (hi : (Edge.order (Fintype.card V) k:K) ≤ r^3)
    (hs : 0 ≤ s) (hW : ∑ e, w e ≤ s^2) :
    Good C (Fintype.card V) N (edgeAt g k c w C) (Edge.Cuts g w)
      (fun X => ∑ e ∈ X, c e ≤ bill c w * (384*A*min r (2*s))) := by
  let u := fun e => min (w e) 1
  have hu : ∀ e, 0 ≤ u e := fun e => le_min (hw e) zero_le_one
  let p := portsFor g k u
  let d := levels V K k
  let _ := portOrder (V:=V) k
  let _ := decideArc p
  obtain ⟨hd,hl,hh⟩ := ports_spec g k u hu (fun e => min_le_right _ _)
  have hδ : (Fintype.card V : K) * (2/2^k) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul,mul_comm]
    exact_mod_cast hk
  have hcost (j) : 0 ≤ p.price c j := sum_nonneg fun e _ => hc e
  have hwt (j) : 0 ≤ p.live d j := by unfold Ports.live; split; exact hd _; exact le_rfl
  have hu' : ∀ e, d (p.port e) ≤ 4*w e := fun e =>
    (hh e).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
  have htotal : ∑ j, p.live d j ≤ (2*s)^2 := by
    apply le_trans _ (by nlinarith : 4 * ∑ e, w e ≤ (2*s)^2)
    unfold Ports.live
    rw [sum_ite_mem,univ_inter,mul_sum]
    exact (sum_image_le_of_nonneg (fun j _ => hd j)).trans (sum_le_sum fun e _ => hu' e)
  have card : Fintype.card (Space V k) = Edge.order (Fintype.card V) k := by
    simp [Space,Edge.order]
  have low : Fintype.card V ≤ Fintype.card (Space V k) := by rw [card,Edge.order]; omega
  have z := vertex_spec p.arc C capA hn low (by rw [card]; exact up) hcost hwt hr
    (by rw [card]; exact hi) (by positivity : 0 ≤ 2*s) htotal
  have hb : bill (p.price c) (p.live d) ≤ 4 * bill c w := by
    rw [p.pairing,bill,mul_sum]
    apply sum_le_sum
    intro e _
    rw [p.value,mul_left_comm (4:K)]
    exact mul_le_mul_of_nonneg_left (hu' e) (hc e)
  unfold edgeAt
  apply Good.map (f:=p.selected) z
  · intro Y hy a b hf
    exact p.pull hwt hδ (by positivity) (fun e => by rw [p.value]; exact hl e) hy a b (Edge.cap hw hf)
  intro Y _ cost
  rw [p.payment]
  have m : 0 ≤ min r (2*s) := le_min (by linarith) (by positivity)
  exact cost.trans ((mul_le_mul_of_nonneg_right hb (by positivity)).trans_eq (by ring))
end Directed.Weighted
