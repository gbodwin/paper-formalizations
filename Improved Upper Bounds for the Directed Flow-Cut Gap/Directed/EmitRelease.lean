import Directed.EmitDigits
namespace Directed.Emit
open Poly Maker Height Finset
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    (U : Finset V) (a b : V) (B L : ℚ)

def audit (w : Message V L) :=
  inspect G U a b (Emit.index V) B (parse (Emit.index V) w)

theorem audit_exact (w : Message V L) :
    let R := rowSet G U a b
    let ix := Emit.index V
    audit G U a b B L w =
      Poly.check (matrix R) (rhs R B) objective (labels ix R) (parse ix w) := by
  rw [audit,inspect_eq,graph_equiv]
  rfl

theorem issued (u : V → ℚ) {w : Message V L} (h : issue G U a b B L u = some w) :
    let n := Fintype.card V
    let R := rowSet G U a b
    let ix := Emit.index V
    let p := parse ix w
    audit G U a b B L w = true ∧ readX p = Maker.best R U B u ∧
      (Poly.supp (readY (labels ix R) p.2)).card ≤ n ∧
      schedule G U b ix p ≤ (1+n*(n+1))*n^3 ∧
      (∀ j, Small (columnBits n (power n L) (coeffBits n L)) (column G U a b ix p j)) ∧
      Small (columnBits n (power n L) (coeffBits n L)) (bill G U a b ix B p) ∧
      Small (n*(power n L+3)) (dot (fun _ => -1) (readX p)) := by
  obtain ⟨c,r,k,_⟩ := issue_spec G U a b B L u h
  have q : (produce U B L u G a b).isSome = true := by
    simpa only [issue,Option.isSome_map] using (Option.isSome_iff_exists.mpr ⟨w,h⟩ :
      (issue G U a b B L u).isSome = true)
  have z := ((produce_iff ..).mp q).2
  rw [audit,inspect_eq]
  exact ⟨c,r,k,schedule_bound ..,audit_digits G U a b _ _ z⟩

theorem recovery_cost {I J : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]
    {A : I → J → ℚ} {d z : J → ℚ} {c : I → ℚ} {e : ℕ}
    (h : Target A c d z e) :
    (∑ i ∈ range (locate h+1), (Rational.vectors I i).card) ≤
      (2^e+1)*width (2^e)^Fintype.card I := by
  have le := (recover_spec h).1
  refine (sum_le_sum (g:=fun _ => width (2^e)^Fintype.card I)
    (fun i hi => vector_bound _ ((Nat.le_of_lt_succ (mem_range.mp hi)).trans le))).trans ?_
  rw [sum_const,card_range,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (Nat.succ_le_succ le)
end Directed.Emit
