import OnlineReachabilityPreservers.LongFifthVolume

/-! Fifth moment estimate for all starts, at arbitrary positive width.
The two long-path factors need no bound on the maximum path length. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.LongFifth
open Finset Detour OrderedExpansion AllCrossings
open Slender (slots)
local notation "Before" => SourceAudit.BeforeIn
variable {n p h W : ℕ} {src : Fin p → List (Fin n)}

def cost (h : ℕ) := 2 * (4*h)^2 * 14

private theorem floor_le {A a : ℕ} (pos : 0 < a) (low : 7*a ≤ A) :
    A ≤ 14*a*(A/(7*a)) := by
  have t := Nat.lt_mul_div_succ A (by positivity : 0 < 7*a)
  rw [Nat.mul_add,Nat.mul_one] at t
  have u : 7*a ≤ 7*a*(A/(7*a)) := Nat.le_mul_of_pos_right _ (Nat.div_pos low (by positivity))
  rw [mul_assoc] at t u ⊢
  omega

theorem scale {A q b : ℕ} (hn : 0 < n) (hq : 0 < q) (qb : q ≤ b)
    (large : 7 * max n b ≤ A)
    (bound : ∀ D T L : ℕ, 0 < L → 2*(q*L+n*D) + b*T + n*D < A → D*T*D*L*D ≤ q) :
    A^5 ≤ 14^5 * (n^3*b*q^2) := by
  let D := A/(7*n)
  let T := A/(7*b)
  let L := A/(7*q)
  have d : A ≤ 14*n*D := floor_le hn (by omega)
  have t : A ≤ 14*b*T := floor_le (by omega) (by omega)
  have l : A ≤ 14*q*L := floor_le hq (by omega)
  have size : D*T*D*L*D ≤ q := by
    apply bound D T L (Nat.div_pos (by omega) (by positivity))
    have dn : 7*n*D ≤ A := Nat.mul_div_le ..
    have tb : 7*b*T ≤ A := Nat.mul_div_le ..
    have lq : 7*q*L ≤ A := Nat.mul_div_le ..
    rw [mul_assoc] at dn tb lq
    omega
  calc
    _ = A*A*A*A*A := by ring
    _ ≤ (14*n*D)*(14*b*T)*(14*n*D)*(14*q*L)*(14*n*D) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul d t) d) l) d
    _ = (14^5*n^3*b*q)*(D*T*D*L*D) := by ring
    _ ≤ (14^5*n^3*b*q)*q := Nat.mul_le_mul_left _ size
    _ = _ := by ring

theorem count (ss : ∀ i, (src i).Nodup) (free : HalfBridgeFree (Before src) (h+5))
    (pos : 0 < h) (wide : 0 < W) :
    let B := ∑ i, (starts src W h i).length
    let q := (eligible src W).card
    let b := slots src W
    B ≤ cost h * max n b ∨ B^5 ≤ (cost h)^5 * (n^3*b*q^2) := by
  intro B q b
  obtain ⟨kept,base,sub,paid,back⟩ := AllCrossings.select ss free (by omega) pos W
  let A := ∑ i, (kept i).length
  by_cases low : A ≤ 14 * max n b
  · exact Or.inl (paid.trans ((Nat.mul_le_mul_left _ low).trans_eq (mul_assoc ..).symm))
  have positive : 0 < A := by omega
  change 0 < ∑ i, (kept i).length at positive
  obtain ⟨⟨i,z⟩,on⟩ := card_pos.mp ((pieceIncidences_card
    (fun i => (sub i).nodup (ss i)) univ).symm ▸ positive)
  have hn := Nat.zero_lt_of_lt z.isLt
  have hq : 0 < q := card_pos.mpr ⟨i,back.long sub (mem_pieceIncidences.mp on).2⟩
  have qb : q ≤ b := by
    unfold q
    rw [card_eq_sum_ones]
    exact sum_le_sum fun j m => Nat.div_pos (mem_filter.mp m).2.le wide
  have size : A^5 ≤ 14^5 * (n^3*b*q^2) :=
    scale hn hq qb (by omega) fun _ _ _ l big => volume ss base sub back l big
  refine Or.inr ((Nat.pow_le_pow_left paid 5).trans ?_)
  rw [cost,mul_pow (2 * (4*h)^2) (∑ i, (kept i).length),mul_pow _ 14,mul_assoc]
  exact Nat.mul_le_mul_left _ size

end OnlineReachabilityPreservers.LongFifth
