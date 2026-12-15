import OnlineReachabilityPreservers.ZoneLindenPrice

/-! The projection estimates together preclude failure. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Linden
open Finset SharedBins Kestrel
variable {n p M k r q t : ℕ} {half : Bool} {rows : Fin p → List (Fin n)}
  {C : Finset (Fin n)} {B : Finset (Fin p)}

theorem joint (h : Failure half n p k M rows) (s : On rows C B)
    (pc : 0 < C.card) (pb : 0 < B.card) (pos : 0 < mass rows)
    (weakD : Weak (hits rows) C.card (mass rows))
    (weakL : Weak (SharedBins.marks rows) B.card (mass rows))
    (cx : M*C.card ≤ 2*(n*mass rows)) (cy : M*B.card ≤ 2*(p*mass rows))
    (prod : M*C.card*(M*B.card) ≤ n*mass rows*(p*mass rows)) : False := by
  obtain ⟨a,b,ab,x,y⟩ := bands (Nat.mul_pos h.hn pos) (Nat.mul_pos h.hp pos) cx cy prod
  obtain ⟨r,pr,v⟩ := priceSide weakD h.hn h.dense pc pos x
  obtain ⟨q,pq,l⟩ := priceSide weakL h.hp h.long pb pos y
  obtain ⟨cut,part,deg,len,keep⟩ := Kestrel.clip h.ss (r*(4*M/n)) (q*(4*M/p))
  have bill := cost (h.sub part) (s.sub part) pr pq deg len
  nlinarith only [Nat.mul_lt_mul_of_pos_left v h.hp,Nat.mul_lt_mul_of_pos_left l h.hn,
    Nat.mul_le_mul_right (n*p*mass rows) ab, Nat.mul_le_mul_left (16*n*p) keep,bill]

end OnlineReachabilityPreservers.Linden
