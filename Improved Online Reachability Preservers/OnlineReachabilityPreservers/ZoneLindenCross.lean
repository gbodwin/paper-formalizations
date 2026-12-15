import OnlineReachabilityPreservers.ZoneLindenSupport

/-! Scale the two projections independently. Charge only the labels in use. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Linden
open Finset SharedBins Kestrel
variable {n p M k r q t : ℕ} {half : Bool} {rows : Fin p → List (Fin n)}
  {C : Finset (Fin n)} {B : Finset (Fin p)}

def fee (M r q : ℕ) (C : Finset (Fin n)) (B : Finset (Fin p)) :=
  r*(p*M*C.card) + q*(n*M*B.card)

theorem cross (h : Failure half n p k M rows) (s : On rows C B)
    (pr : 0 < r) (pq : 0 < q) (pt : 0 < t)
    (deg : ∀ v, (hits rows v).card ≤ t*(r*(4*M/n)))
    (len : ∀ i, (SharedBins.marks rows i).card ≤ t*(q*(4*M/p))) :
    let A := heavy (hits rows) (r*(4*M/n))
    let J := heavy (SharedBins.marks rows) (q*(4*M/p))
    let H := bulk (hits rows) (r*(4*M/n)) + bulk (SharedBins.marks rows) (q*(4*M/p))
    16*(n*p*H) + 5*fee M r q A J ≤ 5*fee M r q C B +
      5*t*fee M r q A J + 32*(n*p*mass (box rows A J)) := by
  intro A J H
  have one := boxCost h (C:=A) (B:=B \ J) (Nat.mul_pos pt pr) pq
    (fun v _ => by rw [mul_assoc]; exact deg v)
    (fun i mi => le_of_not_gt fun b => (mem_sdiff.mp mi).2 (mem_filter.mpr ⟨mem_univ _,b⟩))
  have two := boxCost h (C:=C \ A) (B:=J) pr (Nat.mul_pos pt pq)
    (fun v mv => le_of_not_gt fun b => (mem_sdiff.mp mv).2 (mem_filter.mpr ⟨mem_univ _,b⟩))
    (fun i _ => by rw [mul_assoc]; exact len i)
  have x := split (r*(4*M/n)) s.i J
  have y := split (q*(4*M/p)) s.v A
  rw [← columns h.ss,← columns h.ss] at x
  rw [← rowsSum h.ss,← rowsSum h.ss] at y
  have cz : (C \ A).card + A.card = C.card := card_sdiff_add_card_eq_card (included s.off _)
  have bz : (B \ J).card + J.card = B.card := card_sdiff_add_card_eq_card (included s.none _)
  unfold H fee
  nlinarith only [one,two,congrArg (n*p*·) x,congrArg (n*p*·) y,
    congrArg (r*p*M*·) cz,congrArg (q*n*M*·) bz]

end OnlineReachabilityPreservers.Linden
