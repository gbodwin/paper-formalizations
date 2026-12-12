import OnlineReachabilityPreservers.CurveVolume

/-! A regular comparison with the exact literal maximum. The unused
layer supplies enough pairs even for the larger path budget. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers.Curve

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- Compare to the exact distinct nonempty half-three maximum,
retaining a quarter of its mass at the starting averages. -/
def Quarter (n p : ℕ) : Prop :=
    ∃ paths : Fin p → List (Fin n), Function.Injective paths ∧
      (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧ HalfBridgeFree (Before paths) 3 ∧
      (∀ other : Fin p → List (Fin n), Function.Injective other →
        (∀ i, other i ≠ [] ∧ (other i).Nodup) → HalfBridgeFree (Before other) 3 →
        (∑ i, (other i).length) ≤ ∑ i, (paths i).length) ∧
      let M := ∑ i, (paths i).length
      ∃ v ≤ n, ∃ r ≤ p, ∃ rows : Fin r → List (Fin v),
        Function.Injective rows ∧ (∀ i, rows i ≠ [] ∧ (rows i).Nodup) ∧ BridgeFree (Before rows) 3 ∧
        (∑ i, (rows i).length) ≤ M ∧ M ≤ 4*(∑ i, (rows i).length) ∧
        frozenListCaps n p M rows

theorem pad {n p v r S : ℕ}
    (reserve : v+S ≤ n) (pathsFit : r ≤ p) (pathCap : 4*p ≤ S^2)
    (rows : Fin r → List (Fin v)) (injective : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : BridgeFree (Before rows) 3) :
    ∃ candidate : Fin p → List (Fin n), Function.Injective candidate ∧
      (∀ i, candidate i ≠ [] ∧ (candidate i).Nodup) ∧ BridgeFree (Before candidate) 3 ∧
      (∑ i, (rows i).length) ≤ ∑ i, (candidate i).length := by
  let spare := n-v
  let extra := p-r
  have enoughVertices : S ≤ spare := by dsimp only [spare]; omega
  have bound : S^2 ≤ 4*(spare+2*((spare/2)*(spare-spare/2))) := by
    have left : spare ≤ 2*(spare/2)+1 := by omega
    have right : spare ≤ 2*(spare-spare/2) := by omega
    calc
      _ ≤ spare*spare := by rw [pow_two]; exact Nat.mul_le_mul enoughVertices enoughVertices
      _ ≤ (2*(spare/2)+1)*(2*(spare-spare/2)) := Nat.mul_le_mul left right
      _ = 4*((spare/2)*(spare-spare/2)) + 2*(spare-spare/2) := by ring
      _ ≤ _ := by omega
  have enough : extra ≤ spare+2*((spare/2)*(spare-spare/2)) := by
    dsimp only [extra]
    omega
  have vertexSum : v+spare = n := Nat.add_sub_of_le (by omega)
  have pathSum : r+extra = p := Nat.add_sub_of_le pathsFit
  obtain ⟨padding,padDistinct,padRows,padFree⟩ := literal_full_three_feasible_iff.mpr enough
  obtain ⟨joined,joinedDistinct,joinedRows,joinedFree,joinedMass⟩ :=
    exists_literal_full_disjoint_union rows padding injective padDistinct valid padRows free padFree
  let Output (v' r' : ℕ) : Prop := ∃ candidate : Fin r' → List (Fin v'), Function.Injective candidate ∧
    (∀ i, candidate i ≠ [] ∧ (candidate i).Nodup) ∧ BridgeFree (Before candidate) 3 ∧
    (∑ i, (rows i).length) ≤ ∑ i, (candidate i).length
  have combined : Output (v+spare) (r+extra) :=
    ⟨joined,joinedDistinct,joinedRows,joinedFree,by rw [joinedMass]; omega⟩
  rwa [vertexSum,pathSum] at combined

end OnlineReachabilityPreservers.Curve
