import Directed.FromNine

namespace Directed
open Finset

variable {K V : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype V] [LinearOrder V] {G : V → V → Prop} [DecidableRel G]
    {c w : V → K} {D : Finset (V × V)} {X : Finset V} {s r C : K}

omit [IsStrictOrderedRing K] in
theorem hit_of_cut (hd : ∀ p ∈ D, Far G w p.1 p.2) (hx : Cuts G w X) :
    Hits (rows G D) X := by
  intro S hs
  obtain ⟨p,hp,h⟩ := mem_rows.mp hs
  exact hx _ _ (hd p hp) S h

section Resources

variable {E : Type} [Fintype E] [DecidableEq E] {R : Finset (Finset E)}
    {u p : E → K} {Y : Finset E}

/-- A useful lower bound, valid also for a non-optimal integral cut. -/
theorem flow_le_cut {f : ↥R → K} (hf : Packs p f) (hx : Hits R Y) :
    ∑ S, f S ≤ ∑ x ∈ Y, p x := by
  let u : E → K := fun x => if x ∈ Y then 1 else 0
  have hu : ∀ x, 0 ≤ u x := by intro x; unfold u; split <;> simp
  have h : Covers R u := by
    intro S hs
    obtain ⟨x,hx',hm⟩ := hx S hs
    exact (show (1 : K) ≤ u x by simp [u,hm]).trans (single_le_sum (fun y _ => hu y) hx')
  exact (weak hf hu h).trans_eq (by simp only [bill,u,mul_ite,mul_zero,mul_one,sum_ite_mem,univ_inter])

/-- Both optimizations have the same zero case. A ratio there is intentionally omitted. -/
theorem zero_integral {f : ↥R → K} (hc : ∀ x, 0 ≤ p x)
    (h : Optimal p u f) (hx : Y ∈ winners R p) :
    ∑ x ∈ Y, p x = 0 ↔ ∑ S, f S = 0 := by
  constructor
  · intro he
    exact le_antisymm ((flow_le_cut h.1 (mem_winners.mp hx).1).trans_eq he)
      (sum_nonneg fun S _ => h.1.1 S)
  · intro he
    have ht := (h.zero_iff hc).mp he
    exact le_antisymm (((mem_winners.mp hx).2 _ ht).trans_eq
      (sum_eq_zero (fun _ hm => (mem_filter.mp hm).2))) (sum_nonneg (fun x _ => hc x))

end Resources

variable [FloorSemiring K]

/-- The supplied weights can be any optimal solution, including one chosen to
minimize total weight among tied optima. The cut can be any minimizer for D. -/
theorem cut_flow (h9 : Nine (budget (Fintype.card V)) C) (hC : 1 ≤ C)
    (hc : ∀ x, 0 ≤ c x) (hr : 1 ≤ r) (hn : (Fintype.card V : K) ≤ r^3)
    (hs : 0 ≤ s) (hW : ∑ x, w x ≤ s^2)
    {f : ↥(rows G D) → K} (h : Optimal c w f) (hx : X ∈ winners (rows G D) c) :
    Hits (rows G D) X ∧ (∑ S, f S ≤ ∑ x ∈ X, c x) ∧
    (∑ x ∈ X, c x ≤ (∑ S, f S) * min (96*C*r) (24*C*s)) ∧
    (∑ x ∈ X, c x = 0 ↔ ∑ S, f S = 0) ∧
    (0 < ∑ S, f S → (∑ x ∈ X, c x) / (∑ S, f S) ≤ min (96*C*r) (24*C*s)) := by
  obtain ⟨Y,hy⟩ := solve_total G c w
  obtain ⟨hcut,hcost⟩ := vertex_solver h9 hC hc h.2.1 hr hn hs hW hy
  have ht := hit_of_cut (covers_iff.mp h.2.2.1) hcut
  have hb := ((mem_winners.mp hx).2 Y ht).trans hcost
  rw [← h.2.2.2] at hb
  exact ⟨(mem_winners.mp hx).1,flow_le_cut h.1 (mem_winners.mp hx).1,hb,
    zero_integral hc h hx,fun hp => (div_le_iff₀ hp).mpr (hb.trans_eq (mul_comm _ _))⟩
end Directed
