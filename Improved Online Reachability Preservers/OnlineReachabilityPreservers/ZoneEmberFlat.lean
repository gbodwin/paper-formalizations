import OnlineReachabilityPreservers.ZoneEmberWidth
import OnlineReachabilityPreservers.CrestFlat

/-! An equal-length family retains a uniform fraction throughout the small path range, at every half cutoff from six. This step imposes no degree bounds. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Ember
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}
variable {W M K T s : ℕ}
open Comparison RowBand
variable {R : ℕ}

theorem region (hp : 0 < R) (few : p^3 ≤ R^4*n^2)
    (tall : 2^20*R*max n p ≤ M) : Region n p M := by
  have high : 2^20*max n p ≤ M :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hp)).trans tall
  refine ⟨by omega,by omega,?_⟩
  calc
    _ ≤ 2^65*n^2*(R^4*n^2) := Nat.mul_le_mul_left _ few
    _ = 2^65*R^4*n^4 := by ring
    _ ≤ (2^20*R*max n p)^4 := by
      rw [mul_pow,mul_pow]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide))
        (Nat.pow_le_pow_left (le_max_left ..) _)
    _ ≤ M^4 := Nat.pow_le_pow_left tall _

theorem equal (ss : ∀ i, (rows i).Nodup) (large : 2 ≤ h)
    (free : HalfBridgeFree (Before rows) (h+4)) (r : Region n p (mass rows))
    (hn : 0 < n) (hp : 0 < p) : Flat n p (h+4) (mass rows) 36 := by
  obtain ⟨J,_,_,out,nd,ok,fit,len,_,_,kept⟩ := width ss large free r hn hp (by omega) le_rfl
  have high := r.tall
  let M := mass rows
  change 76*M ≤ _ + M at kept
  have room : Fintype.card J * (4*M/p) ≤ 9 * ∑ j, (out j).length := calc
    _ ≤ 2*p * (4*M/p) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ 2*(4*M) := by rw [mul_assoc];exact Nat.mul_le_mul_left _ (Nat.mul_div_le ..)
    _ ≤ _ := by omega
  have pos : 0 < M := by unfold M; omega
  have loss : 2*Crest.loss 2 9 = 36 := by decide
  rw [← loss]
  exact Crest.flat out nd ok pos (by decide) (by omega) room len (by omega)

theorem uniform (ss : ∀ i, (rows i).Nodup) (large : 2 ≤ h)
    (free : HalfBridgeFree (Before rows) (h+4)) (hn : 0 < n) (hp : 0 < p)
    (pos : 0 < mass rows) (hr : 0 < R) (few : p^3 ≤ R^4*n^2) :
    Flat n p (h+4) (mass rows) (2^22*R) := by
  by_cases high : 2^20*R*max n p ≤ mass rows
  · exact (equal ss large free (region hr few high) hn hp).weaken (by omega)
  exact (of_full (k := h+4) (Cascade.linear hn hp pos (by positivity)
    (le_of_not_ge high)) pos).weaken (by omega)

end OnlineReachabilityPreservers.Detour.Ember
