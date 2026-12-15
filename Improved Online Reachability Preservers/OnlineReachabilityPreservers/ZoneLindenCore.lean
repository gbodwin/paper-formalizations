import OnlineReachabilityPreservers.ZoneLindenCross

/-! A scaled support satisfying one of three cost tests suffices. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Linden
open Finset SharedBins Kestrel
variable {n p M k r q t : ℕ} {half : Bool} {rows : Fin p → List (Fin n)}
  {C : Finset (Fin n)} {B : Finset (Fin p)}

theorem contradiction (h : Failure half n p k M rows) (s : On rows C B)
    (pr : 0 < r) (pq : 0 < q)
    (pos : 0 < mass rows) (small : Small t (n*p*mass rows) (fee M r q C B))
    (deg : ∀ v, (hits rows v).card ≤ t*(r*(4*M/n)))
    (len : ∀ i, (SharedBins.marks rows i).card ≤ t*(q*(4*M/p))) : False := by
  have pt : 0 < t := by unfold Small at small; omega
  let A := heavy (hits rows) (r*(4*M/n))
  let J := heavy (SharedBins.marks rows) (q*(4*M/p))
  let H := bulk (hits rows) (r*(4*M/n)) + bulk (SharedBins.marks rows) (q*(4*M/p))
  let U := r*(4*M/n)*A.card + q*(4*M/p)*J.card
  have mixed := cross h s pr pq pt deg len
  have core := boxCost h (C:=A) (B:=J) (Nat.mul_pos pt pr) (Nat.mul_pos pt pq)
    (fun v _ => by rw [mul_assoc]; exact deg v) (fun i _ => by rw [mul_assoc]; exact len i)
  have size : H ≤ t*U := by
    unfold H U A J
    rw [mul_add]
    exact Nat.add_le_add (ceiling deg) (ceiling len)
  obtain ⟨cut,part,dd,ll,paid⟩ := Kestrel.clip h.ss (r*(4*M/n)) (q*(4*M/p))
  have cap := cost (h.sub part) (s.sub part) pr pq dd ll
  have charge : mass rows + U ≤ mass cut + H := by
    unfold H U A J
    have := heavyBill (hits rows) (r*(4*M/n))
    have := heavyBill (SharedBins.marks rows) (q*(4*M/p))
    omega
  apply impossible (t:=t) (m:=n*p*mass rows) (U:=n*p*U)
    (H:=n*p*H) (D:=n*p*mass (box rows A J)) (Z:=fee M r q A J)
    (Nat.mul_pos (Nat.mul_pos h.hn h.hp) pos) small
  · nlinarith only [Nat.mul_le_mul_left (n*p) size]
  · unfold U fee
    nlinarith only [Nat.mul_le_mul_left (r*p*A.card) (River.floor_bound h.hn h.dense),
      Nat.mul_le_mul_left (q*n*J.card) (River.floor_bound h.hp h.long)]
  · unfold fee
    nlinarith only [Nat.mul_le_mul_left (16*n*p) charge,cap]
  · exact mixed
  · unfold fee
    nlinarith only [core]

end OnlineReachabilityPreservers.Linden
