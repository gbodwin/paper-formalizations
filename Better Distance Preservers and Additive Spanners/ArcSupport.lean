import Orientation
namespace Better.Branch
open Finset
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {π ρ : Scheme G} {P : Arcs V}

theorem support_sub (π : Scheme G) (P : Arcs V) : directed π P ⊆ arcs G := by
  intro e he
  obtain ⟨p,_,i,hi,rfl⟩ := (mem π P).mp he
  exact (π p).w.step i hi

theorem support_preserves (π : Scheme G) (P : Arcs V) :
    Preserves (arcs G) (directed π P) P := by
  intro p hp _
  exact ⟨_,(π p).sh,⟨⟨(π p).w.atV,(π p).w.first,(π p).w.last,fun i hi =>
    (mem π P).mpr ⟨p,hp,i,hi,rfl⟩⟩⟩⟩

theorem overlay_mono (sub : directed ρ P ⊆ directed π P) :
    overlay ρ P ⊆ overlay π P := by
  rintro _ ⟨p,hp,i,hi,rfl⟩
  obtain ⟨q,hq,j,hj,eq⟩ := (mem π P).mp (sub ((mem ρ P).mpr ⟨p,hp,i,hi,rfl⟩))
  exact ⟨q,hq,j,hj,congrArg (fun z : V × V => s(z.1,z.2)) eq.symm⟩

def Minimum (π : Scheme G) (P : Arcs V) :=
  ∀ ρ : Scheme G, (overlay π P).ncard ≤ (overlay ρ P).ncard

/-- Each oriented arc is essential relative to the chosen support. -/
def Irredundant (G : SimpleGraph V) (P A : Arcs V) :=
  ∀ B ⊆ A, Preserves (arcs G) B P → A ⊆ B

/-- Any adequate directed support can be realized, possibly dropping
unused arcs, without changing any route for pairs outside P. -/
theorem restrict_scheme (π : Scheme G) {A : Arcs V} (le : A ⊆ arcs G)
    (pres : Preserves (arcs G) A P) :
    ∃ ρ : Scheme G, directed ρ P ⊆ A ∧ ∀ p ∉ P, ρ p = π p := by
  classical
  have ex (p : V × V) : ∃ r : Route (arcs G) (arcs G) p,
      (p ∈ P → ∀ i < r.n, (r.w.atV i,r.w.atV (i+1)) ∈ A) ∧ (p ∉ P → r = π p) := by
    by_cases h : p ∈ P
    · obtain ⟨n,sh,⟨w⟩⟩ := pres p h ⟨_,⟨(π p).w⟩⟩
      exact ⟨⟨n,w.mono le,sh⟩,fun _ i hi => w.step i hi,fun hn => (hn h).elim⟩
    exact ⟨π p,fun hp => (h hp).elim,fun _ => rfl⟩
  choose ρ h using ex
  refine ⟨ρ,?_,fun p => (h p).2⟩
  intro e he
  obtain ⟨p,hp,i,hi,rfl⟩ := (mem ρ P).mp he
  exact (h p).1 hp i hi

theorem thin_support (π : Scheme G) (P : Arcs V) :
    ∃ ρ : Scheme G, directed ρ P ⊆ directed π P ∧ Irredundant G P (directed ρ P) ∧
      ∀ p ∉ P, ρ p = π p := by
  classical
  let A := (directed π P).powerset.filter (fun T => Preserves (arcs G) T P)
  have ok : directed π P ∈ A :=
    mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),support_preserves π P⟩
  obtain ⟨T,t,small⟩ := exists_min_image A card ⟨_,ok⟩
  obtain ⟨sub,hp⟩ := mem_filter.mp t
  have inside := mem_powerset.mp sub
  obtain ⟨ρ,r,h⟩ := restrict_scheme π (Subset.trans inside (support_sub π P)) hp
  refine ⟨ρ,Subset.trans r inside,?_,h⟩
  intro B b p
  have tB : B ∈ A := mem_filter.mpr ⟨mem_powerset.mpr
    (Subset.trans b (Subset.trans r inside)),p⟩
  exact (eq_of_subset_of_card_le b ((card_le_card r).trans (small _ tB))).symm.subset

theorem Minimum.retain (m : Minimum π P) (sub : directed ρ P ⊆ directed π P) :
    overlay ρ P = overlay π P :=
  Set.eq_of_subset_of_ncard_le (overlay_mono sub) (m ρ)
end Better.Branch
