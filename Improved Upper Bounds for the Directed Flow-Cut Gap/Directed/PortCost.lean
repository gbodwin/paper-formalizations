import Directed.Ports

namespace Directed.Edge.Ports
open Finset
variable {V E P K : Type} [Fintype V] [Fintype E] [Fintype P]
    [DecidableEq (V ⊕ P)] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {g : Graph V E} (p : Ports g P) {c w : E → K} {d : V ⊕ P → K}

def price (c : E → K) (x : V ⊕ P) := ∑ e with p.port e = x, c e
def live (d : V ⊕ P → K) (x : V ⊕ P) := if x ∈ univ.image p.port then d x else 0

omit [Fintype V] [Fintype P] [IsStrictOrderedRing K] [LinearOrder K] in
theorem value (d : V ⊕ P → K) (e : E) : p.live d (p.port e) = d (p.port e) :=
  ite_eq_left (mem_image_of_mem _ (mem_univ e))

omit [IsStrictOrderedRing K] [LinearOrder K] in
theorem pairing (c : E → K) (d : V ⊕ P → K) :
    bill (p.price c) d = ∑ e, c e * d (p.port e) := by
  rw [← sum_fiberwise univ p.port (fun e => c e * d (p.port e))]
  unfold bill price
  apply sum_congr rfl
  intro x _
  rw [sum_mul]
  exact sum_congr rfl fun e he => by rw [(mem_filter.mp he).2]

omit [IsStrictOrderedRing K] [LinearOrder K] in
theorem payment (c : E → K) (T : Finset (V ⊕ P)) :
    ∑ e ∈ p.selected T, c e = ∑ j ∈ T, p.price c j := by
  have h := p.pairing c (fun j => if j ∈ T then 1 else 0)
  simp only [bill, mul_ite, mul_one, mul_zero,sum_ite_mem,univ_inter] at h
  rw [selected, sum_filter]
  exact h.symm

/-- A single port at the tail is enough. Only ports carrying actual edges
contribute weight. The original labels can remain as zero-price vertices. -/
theorem reduce {δ A : K} (hc : ∀ e, 0 ≤ c e)
    (hδ : (Fintype.card V : K) * δ ≤ 1) (h0 : 0 ≤ δ)
    (hd : ∀ j, 0 ≤ d j) (hl : ∀ e, 2 * w e ≤ d (p.port e) + δ)
    (hu : ∀ e, d (p.port e) ≤ 4 * w e) (ha : 0 ≤ A)
    (solve : VertexBound (Fintype.card V + Fintype.card P) (4 * ∑ e, w e) A) :
    ∃ X : Finset E, Cuts g w X ∧ ∑ e ∈ X, c e ≤ bill c w * (4*A) := by
  have hcost (j) : 0 ≤ p.price c j := sum_nonneg fun e _ => hc e
  have hwt (j) : 0 ≤ p.live d j := by unfold live; split; exact hd _; exact le_rfl
  have htotal : ∑ j, p.live d j ≤ 4 * ∑ e, w e := by
    unfold live
    rw [sum_ite_mem, univ_inter,mul_sum]
    exact (sum_image_le_of_nonneg (fun j _ => hd j)).trans (sum_le_sum fun e _ => hu e)
  obtain ⟨Y,hy,hy'⟩ := solve (V ⊕ P) p.arc (p.price c) (p.live d)
    (Fintype.card_sum).le hcost hwt htotal
  have hb : bill (p.price c) (p.live d) ≤ 4 * bill c w := by
    rw [p.pairing,bill,mul_sum]
    apply sum_le_sum
    intro e _
    rw [p.value, mul_left_comm (4:K)]
    exact mul_le_mul_of_nonneg_left (hu e) (hc e)
  refine ⟨p.selected Y,p.pull hwt hδ h0 (fun e => by rw [p.value]; exact hl e) hy,?_⟩
  rw [p.payment]
  exact hy'.trans ((mul_le_mul_of_nonneg_right hb ha).trans_eq (by ring))

end Directed.Edge.Ports
