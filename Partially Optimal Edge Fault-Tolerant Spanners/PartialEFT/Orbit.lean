import PartialEFT.Chamber
namespace PartialEFT.Suzuki
open MulAction Incidence
section
variable (G : Type) {X Y : Type} [Group G] [MulAction G X] [MulAction G Y]
    (x : X) (y : Y)

/-- The vertices and flags are three orbits, the last for the diagonal action.
Pairs of labels related by different group elements give just one incidence. -/
def flags : Incidence (orbit G x) (orbit G y) (orbit G (x,y)) where
  point e := ⟨e.val.1,by
    obtain ⟨a,h⟩ := mem_orbit_iff.mp e.property
    exact mem_orbit_iff.mpr ⟨a,congrArg Prod.fst h⟩⟩
  line e := ⟨e.val.2,by
    obtain ⟨a,h⟩ := mem_orbit_iff.mp e.property
    exact mem_orbit_iff.mpr ⟨a,congrArg Prod.snd h⟩⟩
  unique a b u v := Subtype.ext (Prod.ext (congrArg Subtype.val u) (congrArg Subtype.val v))

def act (g : G) : Move (flags G x y) where
  left := toPerm g
  right := toPerm g
  edge := toPerm g
  pt _ := rfl
  ln _ := rfl

theorem flags_order {K : Type} [Field K] [Fintype K] {T : Twist K}
    [Fintype (orbit G (x,y))] [DecidableEq (orbit G x)] [DecidableEq (orbit G y)]
    (c : Chart (flags G x y) T) (D : (flags G x y).Layers (c.left none)) :
    (flags G x y).LocalOrder (Fintype.card K) := by
  apply extend c D
  · intro z
    obtain ⟨g,h⟩ := exists_smul_eq G (c.left none) z
    exact ⟨act G x y g,h⟩
  · intro z
    obtain ⟨g,h⟩ := exists_smul_eq G (c.right none) z
    exact ⟨act G x y g,h⟩
end

open scoped Pointwise
abbrev Space (K : Type) := Fin 26 → K

/-- Standard nested subspaces in Wilson's 26-dimensional quotient basis,
with the two vectors defining the base flag enumerated first. -/
def axes (K : Type) [Field K] (n : ℕ) : Set (Space K) :=
  {v | ∀ j, n ≤ j.val → v j = 0}

abbrev Candidate (i : ℕ) := Subgroup (Equiv.Perm (Space (Binary i)))

def model (i : ℕ) (H : Candidate i) :=
  flags H (axes (Binary i) 2) (axes (Binary i) 1)

/-- Exact remaining obligations for this particular route to the geometry. -/
def Compatible (i : ℕ) (H : Candidate i) :=
  ∃ c : Chart (model i H) (twist i), Nonempty ((model i H).Layers (c.left none))

theorem from_orbits (h : ∀ i, ∃ H, Compatible i H) : Geometry := by
  classical
  intro i
  obtain ⟨H,c,⟨D⟩⟩ := h i
  let K := Binary i
  let L := orbit H (axes K 2)
  let R := orbit H (axes K 1)
  let E := orbit H (axes K 2,axes K 1)
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofFinite L
  let _ := Fintype.ofFinite R
  let _ := Fintype.ofFinite E
  have eq : Fintype.card K = fieldSize i := by
    rw [← Nat.card_eq_fintype_card]
    exact binary_card i
  refine ⟨L,R,E,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,model i H,?_⟩
  rw [← eq]
  exact flags_order H (axes K 2) (axes K 1) c D

end PartialEFT.Suzuki
