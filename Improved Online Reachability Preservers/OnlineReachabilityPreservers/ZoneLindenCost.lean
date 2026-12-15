import OnlineReachabilityPreservers.ZoneLindenLedger
import OnlineReachabilityPreservers.SluiceColor

/-! The color estimate charges the actual support, even if the nominal
number of copies would exceed a budget. Only one color pair need succeed. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Linden
open Finset SharedBins Kestrel
variable {n p M k r q t : ℕ} {half : Bool} {rows : Fin p → List (Fin n)}
  {C : Finset (Fin n)} {B : Finset (Fin p)}

structure On (rows : Fin p → List (Fin n)) (C : Finset (Fin n)) (B : Finset (Fin p)) : Prop where
  off : ∀ v, v ∉ C → hits rows v = ∅
  none : ∀ i, i ∉ B → SharedBins.marks rows i = ∅

theorem On.sub (s : On rows C B) {out : Fin p → List (Fin n)}
    (part : ∀ i, (out i).Sublist (rows i)) : On out C B := by
  constructor
  · intro v m
    refine subset_empty.mp ?_
    intro i a
    rw [← s.off v m]
    exact mem_occurrences.mpr (List.mem_toFinset.mpr
      ((part i).subset (List.mem_toFinset.mp ((mem_occurrences (marks:=SharedBins.marks out) (i:=i)).mp a))))
  intro i m
  refine subset_empty.mp ?_
  intro v a
  rw [← s.none i m]
  exact List.mem_toFinset.mpr ((part i).subset (List.mem_toFinset.mp a))

theorem cost (h : Failure half n p k M rows) (s : On rows C B)
    (pr : 0 < r) (pq : 0 < q)
    (deg : ∀ v, (hits rows v).card ≤ r*(4*M/n))
    (len : ∀ i, (SharedBins.marks rows i).card ≤ q*(4*M/p)) :
    16*(n*p*mass rows) ≤ 5*(r*(p*M*C.card) + q*(n*M*B.card)) := by
  have hd : 30 ≤ 4*M/n := (Nat.le_div_iff_mul_le h.hn).mpr (by have := h.dense; omega)
  have hl : 30 ≤ 4*M/p := (Nat.le_div_iff_mul_le h.hp).mpr (by have := h.long; omega)
  obtain ⟨out,f,g,part,left,right,keep⟩ := Sluice.color rows h.ss pr pq hd hl deg len
  have plan := s.sub part
  have bill := (h.sub part).grid f g plan.off plan.none left right
  nlinarith only [bill,Nat.mul_le_mul_left (n*p) keep]

theorem boxCost (h : Failure half n p k M rows)
    (pr : 0 < r) (pq : 0 < q)
    (deg : ∀ v ∈ C, (hits rows v).card ≤ r*(4*M/n))
    (len : ∀ i ∈ B, (SharedBins.marks rows i).card ≤ q*(4*M/p)) :
    16*(n*p*mass (box rows C B)) ≤ 5*(r*(p*M*C.card) + q*(n*M*B.card)) := by
  refine cost (h.sub boxPart) ⟨(fun v m => by rw [column,ite_eq_right m]),
    (fun i m => by rw [row,ite_eq_right m])⟩ pr pq ?_ ?_
  · intro v
    rw [column]
    split
    · exact (card_le_card inter_subset_left).trans (deg v (by assumption))
    simp
  intro i
  rw [row]
  split
  · exact (card_le_card inter_subset_left).trans (len i (by assumption))
  simp

end OnlineReachabilityPreservers.Linden
