import OnlineReachabilityPreservers.PrismRoom
import OnlineReachabilityPreservers.DualBoxLiteral

/-! Original-average witnesses for the printed benchmark at cutoff three. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Prism
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p M : ℕ}

theorem eighth (first : M^41 ≤ 2^41*n^9*p^36) (second : M^11 ≤ 2^11*n^2*p^10) :
    Test n p M := by
  refine ⟨8,by decide,?_,?_⟩
  · change 16^8*(3*M)^82 ≤ 8^82*n^18*p^72
    rw [mul_pow,← mul_assoc,show M^82 = (M^41)^2 by ring]
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left first 2)).trans ?_
    rw [show 16^8*3^82*(2^41*n^9*p^36)^2 =
      16^8*3^82*2^82*n^18*p^72 by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  change 16^8*(3*M)^88 ≤ 8^88*n^16*p^80
  rw [mul_pow,← mul_assoc,show M^88 = (M^11)^8 by ring]
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left second 8)).trans ?_
  rw [show 16^8*3^88*(2^11*n^2*p^10)^8 =
    16^8*3^88*2^88*n^16*p^80 by ring]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

theorem frozen (hn : 0 < n) (hp : 0 < p) (denseV : 8*n ≤ M) (denseP : 8*p ≤ M)
    (test : Test n p M ∨ Test p n M) :
    ∃ v ≤ n, ∃ t ≤ p, ∃ clean : Fin t → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      BridgeFree (Before clean) 3 ∧
      M ≤ 8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let d := frozenLowerWidth M n
  let w := frozenLowerWidth M p
  have avail : ∃ m, 0 < m ∧ w*m ≤ n ∧ d*m ≤ p ∧ Regular w d m := by
    rcases test with f|g
    · obtain ⟨m,pos,a,b,reg,_⟩ := room hn hp denseV denseP f
      exact ⟨m,pos,a,b,reg⟩
    obtain ⟨m,pos,a,b,_,reg⟩ := room hp hn denseP denseV g
    exact ⟨m,pos,b,a,reg⟩
  obtain ⟨m,positive,fit,cap,base,distinct,valid,free,_,degrees,_⟩ := avail
  obtain ⟨degreeTwo,lowerV,upperV⟩ := frozenLowerWidth_bounds hn denseV
  obtain ⟨widthTwo,lowerI,upperI⟩ := frozenLowerWidth_bounds hp denseP
  have degreePos : 0 < d := zero_lt_two.trans_le degreeTwo
  have widthPos : 0 < w := zero_lt_two.trans_le widthTwo
  have massFit : w*(d*m) ≤ M := (Nat.mul_le_mul_left w cap).trans upperI
  have nonempty (i) : base i ≠ [] := by
    intro empty
    have same := (valid i).2
    rw [empty,List.length_nil] at same
    omega
  exact frozen_of_compatible_regular_path_block base distinct
    (fun i => ⟨nonempty i,(valid i).1⟩) free (fun i => (valid i).2) degrees
    (Nat.mul_pos widthPos positive) (Nat.mul_pos degreePos positive) widthPos fit cap
    massFit lowerV lowerI (upperV.trans (by omega)) (upperI.trans (by omega))

def Range (n p M : ℕ) : Prop := DualBox.Range n p M ∨ Test n p M ∨ Test p n M

theorem literal (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i ≠ [] ∧ (paths i).Nodup) (half : HalfBridgeFree (Before paths) 3)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (density : Range n p (∑ i, (paths i).length)) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ t ≤ p, ∃ clean : Fin t → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      BridgeFree (Before clean) 3 ∧
      M ≤ 8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  intro M
  rcases density with prev|test
  · exact DualBox.literal paths distinct valid half hn hp dense prev
  by_cases low : M ≤ 8*max n p
  · exact DualBox.literal paths distinct valid half hn hp dense (.inl low)
  exact frozen hn hp (by omega) (by omega) test

/-- The reference mass is attained at both exact budgets before applying the test. -/
theorem extremal (hn : 0 < n) (hp : 0 < p)
    (feasible : ∃ paths : Fin p → List (Fin n), Function.Injective paths ∧
      (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧ HalfBridgeFree (Before paths) 3) :
    ∃ paths : Fin p → List (Fin n), Function.Injective paths ∧
      (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧ HalfBridgeFree (Before paths) 3 ∧
      (∀ other : Fin p → List (Fin n), Function.Injective other →
        (∀ i, other i ≠ [] ∧ (other i).Nodup) → HalfBridgeFree (Before other) 3 →
        (∑ i, (other i).length) ≤ ∑ i, (paths i).length) ∧
      let M := ∑ i, (paths i).length
      Range n p M →
      ∃ v ≤ n, ∃ t ≤ p, ∃ clean : Fin t → List (Fin v),
        Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
        BridgeFree (Before clean) 3 ∧
        M ≤ 8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨paths,inj,valid,half,maximal,dense,_⟩ :=
    localOrderDistinctExtremal_isDense (k := 3) true hp feasible
  exact ⟨paths,inj,valid,half,maximal,literal paths inj valid half hn hp dense⟩

end OnlineReachabilityPreservers.Prism
