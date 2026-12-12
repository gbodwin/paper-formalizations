import OnlineReachabilityPreservers.FullEightLandingOrder

/-! A common starting family for the two full-eight packing arguments. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.EightGroup
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ}

structure Repair (rows core : Fin p → List (Fin n)) (f : Fin p → Fin n → ℕ) : Prop where
  sub : ∀ i, (core i).Sublist (rows i)
  unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ core i → x ∈ core j → y ∈ core i → y ∈ core j → x = y
  safe : NoDirectedComparisonTriangle core
  ranked : EightRanked core f
  lower : (∑ i, (rows i).length) ≤ 31250*∑ i, (core i).length

theorem repair_exists (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (free : BridgeFree (Before rows) 8) : ∃ core f, Repair rows core f := by
  let M := ∑ i, (rows i).length
  let base := removeOppositeIntersections rows
  have sub := removeOppositeIntersections_sublist rows
  have nd (i) : (base i).Nodup := (sub i).nodup (ss i)
  have ok : BridgeFree (Before base) 8 := removeOppositeIntersections_fullFree ss free
  have half : (∑ i, (rows i).length) ≤ 2 * ∑ i, (base i).length :=
    removeOppositeIntersections_mass ss free.halfFree (by decide)
  have one : ∀ ⦃i j x y⦄, i ≠ j → x ∈ base i → x ∈ base j → y ∈ base i → y ∈ base j → x = y :=
    fun {_ _ _ _} ne => removeOppositeIntersections_unique ss free.halfFree (by decide) ne
  obtain ⟨kept,inside,mass,safe⟩ := exists_full_seven_triangle_cut (rows := base) nd (@one) (fun _ h => ok (by omega))
  have simple (i) := (inside i).nodup (nd i)
  have legal : BridgeFree (Before kept) 8 :=
    localOrderAdmissible_of_sublist (paths := base) (kept := kept) (k := 8) (half := false) nd inside ok
  have uniq {i j x y} (ne : i ≠ j) (a : x ∈ kept i) (b : x ∈ kept j)
      (c : y ∈ kept i) (d : y ∈ kept j) : x = y :=
    one ne ((inside i).subset a) ((inside j).subset b) ((inside i).subset c) ((inside j).subset d)
  obtain ⟨core,part,share,f,ranked⟩ :=
    exists_eight_ranked kept simple (@uniq) (fun _ h => legal (by omega)) safe
  have triangle : NoDirectedComparisonTriangle core :=
    safe.of_projection (copies := core) id id
      (fun {i _ _} => listBefore_of_sublist (paths := kept) (cut := core) (simple i) (part i))
  let K := ∑ i, (core i).length
  have lower : M ≤ 31250*K :=
    half.trans ((Nat.mul_le_mul_left 2 (mass.trans (Nat.mul_le_mul_left 25 share))).trans_eq
      (by rw [← mul_assoc,← mul_assoc]; rfl))
  exact ⟨core,f,fun i => (part i).trans ((inside i).trans (sub i)),
    fun {i j _ _} ne a b c d => uniq ne ((part i).subset a) ((part j).subset b)
      ((part i).subset c) ((part j).subset d),triangle,ranked,lower⟩

end OnlineReachabilityPreservers.EightGroup
