import UniqueShortestPaths.DiskFamily

/-! A marked interior point on each geometric edge suffices.
Occurrences live in the disjoint union of characteristic disks, before
gluing. No uniqueness of a preimage in a single boundary arc is needed. -/
noncomputable section
namespace UniqueShortestPaths.Surface
open Topology Set
open scoped Classical
variable {J X E D : Type*} [TopologicalSpace J] [DiscreteTopology J] [TopologicalSpace X]

/-- Closed pieces lie in the source. Only the portion mapping to the
chosen mark of an edge matters. Distinct arcs of one attaching circle
may meet at corners, which do not lie above the mark. -/
structure Reading (F : J → C(Disk,X)) (mark : E → X) (edge : D → E) where
  piece : D → Set (J × Disk)
  closed : ∀ d, IsClosed (piece d)
  hits : ∀ d, ∃ p ∈ piece d, fillAll F p = mark (edge d)
  names : ∀ e p, fillAll F p = mark e → ∃! d, p ∈ piece d
  faithful : ∀ e p d, fillAll F p = mark e → p ∈ piece d → edge d = e

variable {F : J → C(Disk,X)} {mark : E → X} {edge : D → E}

theorem Reading.bijective [Finite D] [Finite J] [T2Space X]
    (r : Reading F mark edge) (h : Interiors F) (hs : ∀ e, OneSide (patch F) (mark e)) :
    Function.Bijective edge := by
  constructor
  · intro d d' he
    obtain ⟨p,hp,ep⟩ := r.hits d
    obtain ⟨q,hq,eq⟩ := r.hits d'
    rw [← he] at eq
    by_contra hne
    let B := ⋃ i ∈ ({d}ᶜ : Set D), r.piece i
    have hb : IsClosed B := (toFinite _).isClosed_biUnion (fun i _ => r.closed i)
    let S := fillAll F ⁻¹' {mark (edge d)}
    have cov : S ⊆ r.piece d ∪ B := by
      intro z hz
      obtain ⟨i,hi,_⟩ := r.names _ _ hz
      by_cases hd : i = d
      · exact .inl (hd ▸ hi)
      exact .inr (mem_biUnion (show i ∈ ({d}ᶜ : Set D) from hd) hi)
    have hk := (h.connected (hs (edge d))).2
    obtain ⟨z,hz,hzd,hzb⟩ := isPreconnected_closed_iff.mp hk _ _ (r.closed d) hb cov
      ⟨p,ep,hp⟩ ⟨q,eq,mem_biUnion (show d' ∈ ({d}ᶜ : Set D) from Ne.symm hne) hq⟩
    obtain ⟨i,hi,hzi⟩ := mem_iUnion₂.mp hzb
    exact hi ((r.names _ _ hz).unique hzi hzd)
  intro e
  obtain ⟨p,hp⟩ := (h.connected (hs e)).1
  obtain ⟨d,hd,_⟩ := r.names _ _ hp
  exact ⟨d,r.faithful e p d hp hd⟩

end UniqueShortestPaths.Surface
