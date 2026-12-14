import OnlineReachabilityPreservers.SlenderVolume

/-! No hypothesis relating the width to the input mass. The estimate
counts starts on the original lists, including overlapping returns. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Slender
open Finset Detour OrderedExpansion AllCrossings
open HalfCrossing (block marked mem_marked)
local notation "Before" => SourceAudit.BeforeIn
variable {n p h W D L : ℕ} {src kept : Fin p → List (Fin n)}

def slots {V : Type} (rows : Fin p → List V) (W : ℕ) :=
  ∑ i ∈ eligible rows W, (rows i).length/W

def cost (h : ℕ) := 2 * (4*h)^2 * 16

private theorem floor_le {A a : ℕ} (pos : 0 < a) (low : 16*a ≤ A) :
    A ≤ 16*a*(A/(8*a)) := by
  have t := Nat.lt_mul_div_succ A (by positivity : 0 < 8*a)
  rw [Nat.mul_add,Nat.mul_one] at t
  have u : 8*a ≤ 8*a*(A/(8*a)) := Nat.le_mul_of_pos_right _ (Nat.div_pos (by omega) (by positivity))
  rw [mul_assoc] at t u ⊢
  omega

theorem scale {A q b : ℕ} (hn : 0 < n) (hq : 0 < q)
    (large : 16 * max n q ≤ A)
    (bound : (A - 2*(q*(A/(8*q))+n*(A/(8*n)))) * (A/(8*n)) * (A/(8*q)) * (A/(8*n)) ≤ b*q) :
    A^4 ≤ 16^4 * (n^2*b*q^2) := by
  let D := A/(8*n)
  let L := A/(8*q)
  let C := A - 2*(q*L+n*D)
  have d : A ≤ 16*n*D := floor_le hn (by omega)
  have l : A ≤ 16*q*L := floor_le hq (by omega)
  have c : A ≤ 2*C := by
    have left : 8*n*D ≤ A := Nat.mul_div_le ..
    have right : 8*q*L ≤ A := Nat.mul_div_le ..
    rw [mul_assoc] at left right
    unfold C
    omega
  calc
    _ = A*A*A*A := by ring
    _ ≤ (2*C)*(16*n*D)*(16*q*L)*(16*n*D) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul c d) l) d
    _ = (2*16^3*n^2*q)*(C*D*L*D) := by ring
    _ ≤ (2*16^3*n^2*q)*(b*q) := Nat.mul_le_mul_left _ bound
    _ = (2*16^3)*(n^2*b*q^2) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

theorem count (ss : ∀ i, (src i).Nodup) (free : HalfBridgeFree (Before src) (h+4))
    (pos : 0 < h) (W : ℕ) :
    let B := ∑ i, (starts src W h i).length
    let q := (eligible src W).card
    B ≤ cost h * max n q ∨ B^4 ≤ (cost h)^4 * (n^2*slots src W*q^2) := by
  intro B q
  obtain ⟨kept,base,sub,paid,back⟩ := AllCrossings.select ss free (by omega) pos W
  let A := ∑ i, (kept i).length
  by_cases low : A ≤ 16 * max n q
  · exact Or.inl (paid.trans ((Nat.mul_le_mul_left _ low).trans_eq (mul_assoc ..).symm))
  have positive : 0 < A := by omega
  change 0 < ∑ i, (kept i).length at positive
  obtain ⟨⟨i,z⟩,on⟩ := card_pos.mp ((pieceIncidences_card
    (fun i => (sub i).nodup (ss i)) univ).symm ▸ positive)
  have hn := Nat.zero_lt_of_lt z.isLt
  have hq : 0 < q := card_pos.mpr ⟨i,back.long sub (mem_pieceIncidences.mp on).2⟩
  have size : A^4 ≤ 16^4 * (n^2*slots src W*q^2) :=
    scale hn hq (by omega) (volume ss base sub back (A/(8*n)) (A/(8*q))
      (Nat.div_pos (by omega) (by positivity)))
  refine Or.inr ((Nat.pow_le_pow_left paid 4).trans ?_)
  rw [cost,mul_pow (2 * (4*h)^2) (∑ i, (kept i).length),mul_pow _ 16,mul_assoc]
  exact Nat.mul_le_mul_left _ size

end OnlineReachabilityPreservers.Slender
