import OnlineReachabilityPreservers.ZoneEmberDegree
import OnlineReachabilityPreservers.TurnCleaning

/-! The uniform one-bound criterion is necessary as well as sufficient. It applies simultaneously at all half cutoffs from six and transfers to distinct nonempty witnesses. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Ember
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}
variable {W M K T s : ℕ}
open Comparison RowBand
variable {C R : ℕ}

theorem necessary (proof : Clean n p (h+4) M C) : One n p (h+4) M C := by
  obtain ⟨v,hv,q,hq,out,ss,ok,low,high,caps⟩ := proof
  refine ⟨v,hv,q,hq,out,ss,ok,low,high,fun z => ?_⟩
  let S := ∑ i, (out i).length
  let d := (occurrences (fun i => (out i).toFinset) z).card
  have up : (d:ℝ) ≤ 4*((S:ℝ)/v) := by
    simpa only [Fintype.card_fin] using (caps.1 z).2
  rw [← mul_div_assoc] at up
  have pos : (0:ℝ) < v := by exact_mod_cast Nat.zero_lt_of_lt z.isLt
  have bound : d*v ≤ 4*S := by exact_mod_cast (le_div_iff₀ pos).mp up
  rw [mul_comm]
  exact bound.trans (Nat.mul_le_mul_left 4 high)

def Uniform (R C : ℕ) (goal : ℕ → ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ ⦃n p h⦄, 0 < n → 0 < p → 2 ≤ h → p^3 ≤ R^4*n^2 →
    ∀ rows : Family n p, (∀ i, (rows i).Nodup) → HalfBridgeFree (Before rows) (h+4) →
      0 < mass rows → goal n p (h+4) (mass rows) C

theorem uniform_iff (hr : 0 < R) :
    (∃ C, Uniform R C Clean) ↔ ∃ C, Uniform R C One := by
  constructor
  · rintro ⟨C,t⟩
    exact ⟨C,fun _ _ _ hn hp large few rows ss ok pos =>
      necessary (t hn hp large few rows ss ok pos)⟩
  rintro ⟨C,t⟩
  exact ⟨cost C R,fun _ _ _ hn hp large few rows ss ok pos =>
    (t hn hp large few rows ss ok pos).clean large hn hp pos hr few⟩

theorem One.literal (u : One n p (h+4) (mass rows) C) (large : 2 ≤ h)
    (hn : 0 < n) (hp : 0 < p) (valid : LiteralHalf (h+4) rows)
    (dense : n ≤ mass rows) (hr : 0 < R) (few : p^3 ≤ R^4*n^2) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ out : Family v q, LiteralHalf (h+4) out ∧
      mass rows ≤ (18*cost C R)*mass out ∧ mass out ≤ mass rows ∧ listOutputAverageCaps out :=
  WindowPair.Turn.distinct valid (by omega) hn hp dense
    (u.clean large hn hp (hn.trans_le dense) hr few)

end OnlineReachabilityPreservers.Detour.Ember
