import OnlineReachabilityPreservers.ZoneAmberOutput
import OnlineReachabilityPreservers.RowBandCriterion

/-! For the output averages it suffices to handle linear inputs with the earliest-route property on every triangle. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Amber
open Finset HalfCrossing Yew Zinnia
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows : Fin p → List (Fin n)}
open Comparison

theorem reduce_rows (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6) :
    ∃ core : Family n p, (∀ i, (core i).Sublist (rows i)) ∧
      HalfBridgeFree (Before core) 6 ∧ Unique core ∧ Regular core ∧
      mass rows ≤ 24 * mass core := by
  let base := removeOppositeIntersections rows
  have sub := removeOppositeIntersections_sublist rows
  have one : Unique base := fun {_ _ _ _} e =>
    removeOppositeIntersections_unique ss free (by decide) e
  have part (i) := (sub i).nodup (ss i)
  have good : HalfBridgeFree (Before base) 6 :=
    localOrderAdmissible_of_sublist (half := true) (k := 6) ss sub free
  obtain ⟨core,cut,share,sel⟩ := select_subrows base part
  have down (i) := (cut i).trans (sub i)
  refine ⟨core,down,localOrderAdmissible_of_sublist (half := true) ss down free,
    fun {i j _ _} e l a r b => one e ((cut i).subset l) ((cut j).subset a)
      ((cut i).subset r) ((cut j).subset b),sel.regular one good part cut,?_⟩
  have start : mass rows ≤ 2 * mass base := removeOppositeIntersections_mass ss free (by decide)
  exact start.trans ((Nat.mul_le_mul_left 2 share).trans_eq (by rw [← mul_assoc]; rfl))

def Remaining (C : ℕ) :=
  ∀ ⦃n p : ℕ⦄ (rows : Family n p), (∀ i, (rows i).Nodup) →
    HalfBridgeFree (Before rows) 6 → Unique rows → Regular rows → 0 < mass rows →
    RowBand.Flat n p 6 (mass rows) C

theorem reduction {C : ℕ} (h : Remaining C) : RowBand.Test 6 (24*C) := by
  intro n p input nd ok pos
  obtain ⟨core,sub,free,one,reg,share⟩ := reduce_rows nd ok
  obtain ⟨v,hv,q,hq,a,pq,pa,low,rest⟩ :=
    h core (fun i => (sub i).nodup (nd i)) free one reg (Nat.pos_of_mul_pos_left (pos.trans_le share))
  exact ⟨v,hv,q,hq,a,pq,pa,share.trans ((Nat.mul_le_mul_left 24 low).trans_eq
    (mul_assoc ..).symm),rest⟩

theorem test_iff : (∃ C, RowBand.Test 6 C) ↔ ∃ C, Remaining C :=
  ⟨fun ⟨C,h⟩ => ⟨C,fun _ _ a e f _ _ => h a e f⟩,fun ⟨_,h⟩ => ⟨_,reduction h⟩⟩

theorem indexed_iff : (∃ L, RowBand.Indexed 6 L) ↔ ∃ C, Remaining C :=
  (RowBand.indexed_iff_test (by decide) (by decide)).trans test_iff

theorem literal_iff : (∃ L, RowBand.Literal 6 L) ↔ ∃ C, Remaining C :=
  (RowBand.literal_iff_test (by decide) (by decide)).trans test_iff

end OnlineReachabilityPreservers.Amber
