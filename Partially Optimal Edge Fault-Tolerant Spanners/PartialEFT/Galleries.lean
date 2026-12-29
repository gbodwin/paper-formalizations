import PartialEFT.Apartment

namespace PartialEFT.Suzuki.Apartment
open MulAction Incidence
variable {G X : Type} [Group G] [MulAction G X] (A : Apartment G X)

abbrev system := flags G (A.o false) (A.o true)
def initial : orbit G (A.o false) := ⟨A.o false,mem_orbit_self _⟩
def edge (g : G) : orbit G (A.o false,A.o true) :=
  ⟨g • (A.o false,A.o true),mem_orbit_iff.mpr ⟨g,rfl⟩⟩

theorem realize (e : orbit G (A.o false,A.o true)) : ∃ g : G, A.edge g = e := by
  obtain ⟨g,h⟩ := mem_orbit_iff.mp e.property
  exact ⟨g,Subtype.ext h⟩

theorem atRight (x : orbit G (A.o true)) :
    A.h true x.val % 2 = 1 ∧ A.h true x.val < 8 := by
  obtain ⟨b,p,_⟩ := A.label (A.vertex x)
  simp [oddSide] at p
  exact ⟨p,by omega⟩

def grading : A.system.Layers A.initial where
  p z := A.h false z.val
  r z := A.h true z.val
  root z := by
    refine ⟨fun e => Subtype.ext ((A.label (A.vertex z)).2.2 e),?_⟩
    rintro rfl
    change A.h false (A.o false) = 0
    rw [← A.start]
    exact A.rank 0 (by decide)
  even z := by
    have := (A.label (A.vertex z)).2.1
    simp [oddSide] at this
    omega
  odd z := (A.atRight z).1
  pointBound z := (A.label (A.vertex z)).1
  lineBound z := (A.atRight z).2
  step e := by
    obtain ⟨g,rfl⟩ := A.realize e
    exact (A.step (A.cover g false)).2.symm
  parentP z pos lt := by
    obtain ⟨g,h,d,u⟩ := A.descend (A.vertex z) pos lt
    refine ⟨A.edge g,⟨Subtype.ext h,d⟩,?_⟩
    intro y
    obtain ⟨a,rfl⟩ := A.realize y
    rintro ⟨v,k⟩
    exact Subtype.ext (Prod.ext (Eq.trans (congrArg Subtype.val v) h.symm)
      (u a (congrArg Subtype.val v) k))
  parentR z := by
    have r := A.atRight z
    obtain ⟨g,h,d,u⟩ := A.descend (A.vertex z) (by omega) r.2
    refine ⟨A.edge g,⟨Subtype.ext h,d⟩,?_⟩
    intro y
    obtain ⟨a,rfl⟩ := A.realize y
    rintro ⟨v,k⟩
    exact Subtype.ext (Prod.ext (u a (congrArg Subtype.val v) k)
      (Eq.trans (congrArg Subtype.val v) h.symm))

noncomputable def gradingAt (x : orbit G (A.o false)) : A.system.Layers x := by
  classical
  let g := Classical.choose (exists_smul_eq G A.initial x)
  have eq : (act G (A.o false) (A.o true) g).left A.initial = x :=
    Classical.choose_spec (exists_smul_eq G A.initial x)
  exact eq ▸ (act G (A.o false) (A.o true) g).transport A.grading

theorem girth : A.system.Girth16 := rooted_girth fun x => ⟨A.gradingAt x⟩

theorem certified {K : Type} [Field K] [Fintype K] {T : Twist K}
    [Fintype (orbit G (A.o false,A.o true))] [DecidableEq (orbit G (A.o false))]
    [DecidableEq (orbit G (A.o true))] (c : Chart A.system T) :
    A.system.LocalOrder (Fintype.card K) :=
  flags_order G _ _ c (A.gradingAt _)

end PartialEFT.Suzuki.Apartment
