import OnlineReachabilityPreservers.WindowStripBudget
import OnlineReachabilityPreservers.WindowStripPacking

/-! Every main path with the prescribed scores loses more than half its
length even after multiplying by r. Other paths cannot gain more than r-fold. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.WindowStrip
open Finset RankWindows
variable {n b c r L target : ℕ} {rows : Fin b → List (Fin n)} {i : Fin b}

theorem ceiling (nd : (rows i).Nodup) (pack : HalfSixRowPacking rows i L c r target) :
    target ≤ r * (rows i).length := by
  obtain ⟨q,_,lists,sub,apart,short,keep,_⟩ := pack
  let p : Parts (rows i) q L := ⟨(rows i).length,nd,lists,sub,apart,short⟩
  have empty : p.tail = ∅ := eq_empty_of_forall_notMem fun _ h =>
    (p.fit (mem_filter.mp h).1).not_ge (mem_filter.mp h).2
  have bound := p.total
  rw [empty,card_empty,zero_add] at bound
  exact keep.trans (Nat.mul_le_mul_left r bound)

structure Profile (c r W m d D K S B : ℕ) : Prop where
  pb : 0 < B
  ps : 0 < S
  pk : 0 < K
  scale : K = 16*(8*c+1)*(2*r+1)
  enough : 8*c*(1+B*K) ≤ S
  pref : K*m = B*D
  width : D = K*K*S
  size : d = K*S
  len : W = B*D
  big : 16 ≤ d
  room : ∀ x, m ≤ x → x < W → 4^(x%(K*K)+1) ≤ x/D

theorem loss {W m d D K S B : ℕ} (g : Profile c r W m d D K S B)
    (avg : d/4 ≤ L) (upper : L ≤ d) (nd : (rows i).Nodup) (len : (rows i).length = W)
    (cost : ∀ z ∈ rows i, m ≤ (rows i).idxOf z →
      rowStartRank rows i (RowArcStart rows i z) =
        ((rows i).idxOf z/D - 4^((rows i).idxOf z%(K*K)+1))*D)
    (prev : ∀ z ∈ rows i, m ≤ (rows i).idxOf z →
      rowStartRank rows i (RowEarlyStart rows i z) = (rows i).idxOf z-1)
    (pack : HalfSixRowPacking rows i L c r target) : 2*target < W := by
  obtain ⟨q,fit,lists,sub,apart,short,keep,arc,early⟩ := pack
  rw [len] at fit
  let p : Parts (rows i) q d := ⟨m,nd,lists,sub,apart,fun j => (short j).trans upper⟩
  have pd : 0 < D := by rw [g.width];exact Nat.mul_pos (Nat.mul_pos g.pk g.pk) g.ps
  have high := packing_bound (p.pack (paths := rows) (P := i) pd (len.trans g.len)
    (fun x lo hi => g.room x lo (hi.trans_eq len)) cost prev arc early) g.width g.ps
  have all := p.total.trans (Nat.add_le_add_right high m)
  have cap : q ≤ 8*c*(1+B*D/d) := by
    rw [← g.len]
    exact (fit.trans (Nat.mul_le_mul_left _ (slots g.big avg))).trans_eq (by ring)
  rw [g.len]
  refine lt_of_le_of_lt ?_ (insufficient g.pb g.ps g.pk g.scale g.enough g.pref g.width g.size cap)
  rw [mul_assoc 2 r]
  exact Nat.mul_le_mul_left 2 (keep.trans (Nat.mul_le_mul_left _ all))

end OnlineReachabilityPreservers.WindowStrip
