import OnlineReachabilityPreservers.ZoneKestrelHeavy

/-! Combine the plain rectangle, both cross terms and the heavy intersection. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Kestrel
open Finset SharedBins
variable {n p M k r q : ℕ} {half : Bool} {rows : Fin p → List (Fin n)}
  {C : Finset (Fin n)} {B : Finset (Fin p)}

theorem Failure.contradiction (h : Failure half n p k M rows)
    (tail : 31*M ≤ 32*mass rows)
    (deg : ∀ v, (hits rows v).card ≤ 3*(4*M/n))
    (len : ∀ i, (SharedBins.marks rows i).card ≤ 3*(4*M/p)) : False := by
  let C := heavy (hits rows) (4*M/n)
  let B := heavy (SharedBins.marks rows) (4*M/p)
  let H := bulk (hits rows) (4*M/n) + bulk (SharedBins.marks rows) (4*M/p)
  let U := 4*M/n*C.card + 4*M/p*B.card
  have cross := h.cross deg len
  have core := h.boxCost (C:=C) (B:=B) (r:=3) (q:=3) (Or.inr rfl) (Or.inr rfl)
    (fun v _ => deg v) (fun i _ => len i)
  norm_num at core
  have size : H ≤ 3*U := by
    unfold H U C B
    have := ceiling deg
    have := ceiling len
    omega
  have pay : 2*(mass rows + U) ≤ M + 2*H := by
    unfold H U C B
    have := h.plain
    have := heavyBill (hits rows) (4*M/n)
    have := heavyBill (SharedBins.marks rows) (4*M/p)
    omega
  have pos := Nat.mul_pos h.hn h.hp
  apply impossible (M:=n*p*M) (m:=n*p*mass rows) (U:=n*p*U)
    (H:=n*p*H) (D:=n*p*mass (box rows C B)) (Z:=p*M*C.card+n*M*B.card)
  · exact Nat.mul_pos pos (h.hn.trans_le (by have := h.dense; omega))
  · nlinarith only [Nat.mul_le_mul_left (n*p) tail]
  · nlinarith only [Nat.mul_le_mul_left (n*p) size]
  · unfold U
    nlinarith only [Nat.mul_le_mul_left (p*C.card) (River.floor_bound h.hn h.dense),
      Nat.mul_le_mul_left (n*B.card) (River.floor_bound h.hp h.long)]
  · nlinarith only [Nat.mul_le_mul_left (n*p) pay]
  · exact cross
  · omega

end OnlineReachabilityPreservers.Kestrel
