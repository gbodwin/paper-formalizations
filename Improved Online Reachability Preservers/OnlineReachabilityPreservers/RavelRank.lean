import OnlineReachabilityPreservers.HalfSixScoreGap
import OnlineReachabilityPreservers.HalfSixCapacityTrim
import OnlineReachabilityPreservers.BlockSamplePieces

/-! One block number for both types of repeated paths in a half-six bridge. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Ravel
open Finset
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p L : ℕ} {rows : Fin p → List (Fin n)} {i : Fin p} {x y : Fin n}

noncomputable def early (rows : Fin p → List (Fin n)) (i : Fin p) (x : Fin n) :=
  rowStartRank rows i (RowEarlyStart rows i x)

theorem early_le (rows : Fin p → List (Fin n)) (i : Fin p) {x} (on : x ∈ rows i) :
    early rows i x ≤ (rows i).idxOf x :=
  rowStartRank_le _ on fun _ h e => h.1.2.2.asymm e.2.2

def Return (rows : Fin p → List (Fin n)) (i : Fin p) (x y : Fin n) : Prop :=
  Before rows i y x ∧ ∃ a c z, i ≠ a ∧ i ≠ c ∧ Before rows a x z ∧ Before rows c z y

/-- A key used to group all pieces with the same early block number. -/
noncomputable def key (rows : Fin p → List (Fin n)) (L : ℕ) (i : Fin p) (x : Fin n) :
    Fin (n+1) :=
  ⟨early rows i x / L % (n+1), Nat.mod_lt _ (by omega)⟩

theorem key_val (nd : (rows i).Nodup) (on : x ∈ rows i) :
    (key rows L i x).val = early rows i x / L := by
  have size : (rows i).length ≤ n := by
    rw [← List.toFinset_card_of_nodup nd]
    simpa using card_le_univ (rows i).toFinset
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt
    ((Nat.div_le_self _ L).trans ((early_le rows i on).trans List.idxOf_le_length)) (by omega))

/-- Count the distinct early block numbers at landing points strictly
below the block of the latest early landing. -/
noncomputable def lower (rows : Fin p → List (Fin n)) (L : ℕ) (i : Fin p) (x : Fin n) :=
  ((rows i).toFinset.filter fun y => Return rows i x y ∧
    (rows i).idxOf y / L < early rows i x / L).image (key rows L i)

theorem apart (nd : (rows i).Nodup) (on : x ∈ rows i) :
    key rows L i x ∉ lower rows L i x := by
  intro hit
  obtain ⟨y,hy,e⟩ := mem_image.mp hit
  obtain ⟨m,_,lt⟩ := mem_filter.mp hy
  have hy := List.mem_toFinset.mp m
  have same := congrArg Fin.val e
  rw [key_val nd hy,key_val nd on] at same
  exact lt.not_ge (same.symm.trans_le (Nat.div_le_div_right (early_le rows i hy)))

theorem below (m : y ∈ rows i) (on : x ∈ rows i) {a c : Fin p} {z : Fin n}
    (ia : i ≠ a) (ic : i ≠ c) (xz : Before rows a x z) (zy : Before rows c z y)
    (avoid : key rows L i y ∉ lower rows L i x) :
    early rows i x / L ≤ (rows i).idxOf y / L := by
  by_contra! lt
  have strict := lt.trans_le (Nat.div_le_div_right (early_le rows i on))
  have step : Before rows i y x := ⟨m,on,lt_of_not_ge fun le => strict.not_ge (Nat.div_le_div_right le)⟩
  exact avoid (mem_image.mpr ⟨y,mem_filter.mpr
    ⟨List.mem_toFinset.mpr m,⟨step,a,c,z,ia,ic,xz,zy⟩,lt⟩,rfl⟩)

theorem above (free : HalfBridgeFree (Before rows) 6)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y)
    (safe : ∀ P z B, ¬ SharedDeparture rows P z B)
    (pos : 0 < early rows i x) (arc : RowArcStart rows i x y) :
    (rows i).idxOf y ≤ early rows i x :=
  (le_rowStartRank _ arc.1.1 arc).trans (rowArcRank_le_earlyRank free unique safe pos)

end OnlineReachabilityPreservers.Ravel
