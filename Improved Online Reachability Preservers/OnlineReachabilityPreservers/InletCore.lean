import OnlineReachabilityPreservers.InletCut
import OnlineReachabilityPreservers.InletFan
import OnlineReachabilityPreservers.InletWidth
import OnlineReachabilityPreservers.MixedBlockObstruction

/-! A necessary obstruction on every qualifying repair. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Inlet
open Finset MixedBlock
local notation "Before" => SourceAudit.BeforeIn
variable {n p M r h : ℕ} {rows : Fin p → List (Fin n)}

def Dense (rows : Fin p → List (Fin n)) (M r h : ℕ) : Prop :=
  let S := cells (gridMixed rows (M/p))
  ∃ U ⊆ S, 40*r*(S \ U).card < M ∧ M < 40*U.card ∧
    ∀ v ∈ U, Rich rows (M/p) h U v ∧
      ∃ D, D.card = h/2+1 ∧ Fan rows (M/p) U v D

def Persistent (rows : Fin p → List (Fin n)) (r h : ℕ) : Prop :=
  let M := ∑ i, (rows i).length
  PersistentPacking rows ∧
  ∀ kept : Fin p → List (Fin n), (∀ i, (kept i).Sublist (rows i)) →
    (∀ ⦃i j x y⦄, i ≠ j → x ∈ kept i → x ∈ kept j → y ∈ kept i → y ∈ kept j → x = y) →
    (∀ P z B, ¬ SharedDeparture kept P z B) →
    M ≤ 10*∑ i, (kept i).length → Dense kept M r h

def loss (n p M r h : ℕ) :=
  max (halfSixGridLoss n p M) (scaled n p M (r*((4*h)*(4*h))))

theorem dichotomy (pr : 0 < r) (ph : 0 < h)
    (mixed : M < 20*(∑ i, (gridMixed rows (M/p) i).card)) :
    Dense rows M r h ∨
    ∃ T : Fin p → Finset (Fin n), (∀ i, T i ⊆ (rows i).toFinset) ∧ Safe rows (M/p) T ∧
      M ≤ 40*(r*((4*h)*(4*h)))*∑ i, (T i).card := by
  let S := cells (gridMixed rows (M/p))
  obtain ⟨U,sub,ok,A,B,cover⟩ := peel rows (M/p) h S
  by_cases few : 40*r*(S \ U).card < M
  · left
    have few' : 40*(S \ U).card < M :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ pr)) few
    have large : M < 20*S.card := by unfold S; rwa [cell_count]
    have sum := card_sdiff_add_card_eq_card sub
    refine ⟨U,sub,few,by omega,fun v on => ⟨ok v on,(ok v on).fan (Nat.mul_div_le h 2)⟩⟩
  right
  obtain ⟨T,inside,safe,mass⟩ := cover.select ph sdiff_subset
  refine ⟨T,?_,safe,?_⟩
  · intro i x hx
    have on : (i,x) ∈ S := (mem_sdiff.mp (inside (cell_mem.mpr hx))).1
    exact (mem_filter.mp (cell_mem.mp on)).1
  rw [← mul_assoc 40 r, mul_assoc (40*r)]
  exact (le_of_not_gt few).trans (Nat.mul_le_mul_left _ mass)

end OnlineReachabilityPreservers.Inlet
