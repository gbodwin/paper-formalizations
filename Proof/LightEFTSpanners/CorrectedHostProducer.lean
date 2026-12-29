import LightEFTSpanners.CorrectedFairRun
import LightEFTSpanners.StoredForestComponentIndices
import LightEFTSpanners.StoredVertexPairEncoding

/-! Construct all labels, host records, incidences, and the finite equality
and enumeration procedures needed at runtime, from lists of forest edges.
Component indices retain their mathematical type. Quotient elimination uses
the least reachable vertex, so execution needs no choice of representatives. -/
namespace LightEFTSpanners.Raw.Hosts
open SimpleGraph Finset StoredCanonicalComponents StoredForestHosts
open StoredEdgeComponent StoredDiscoveredHosts StoredVertexPairs
variable {n p : ℕ}

abbrev Edges (n : ℕ) := List (Fin n × Fin n)
abbrev Forests (n p : ℕ) := Fin p → Edges n
abbrev Index (es : Forests n p) := ForestComponentIndex (family es)

def root (xs : Edges n) :
    (ExecutableVoting.graph (StoredSample.edgeSet xs)).ConnectedComponent → Fin n :=
  Quot.lift (representative xs) (representative_eq xs)

theorem root_spec (xs : Edges n)
    (c : (ExecutableVoting.graph (StoredSample.edgeSet xs)).ConnectedComponent) :
    (ExecutableVoting.graph (StoredSample.edgeSet xs)).connectedComponentMk (root xs c) = c := by
  obtain ⟨v,rfl⟩ := Quot.mk_surjective c
  exact (ConnectedComponent.sound (representative_reachable xs v)).symm

def code (es : Forests n p) (j : Index es) : Fin p × Fin n :=
  (j.1,root (es j.1) j.2)

theorem code_injective (es : Forests n p) : Function.Injective (code es) := by
  let decode : Fin p × Fin n → Index es := fun a =>
    ⟨a.1,(family es a.1).connectedComponentMk a.2⟩
  have h : Function.LeftInverse decode (code es) := by
    rintro ⟨i,c⟩
    exact congrArg (Sigma.mk i) (root_spec (es i) c)
  exact h.injective

def indexEq (es : Forests n p) : DecidableEq (Index es) :=
  fun x y => decidable_of_iff (code es x = code es y) (code_injective es).eq_iff

@[instance_reducible] def finiteIndex (es : Forests n p) : Fintype (Index es) :=
  ⟨⟨(indices es : Multiset (Index es)),indices_nodup es⟩,
    fun j => Multiset.mem_coe.mpr (indices_all es j)⟩

def host (es : Forests n p) (j : Index es) : Finset (Key n) :=
  StoredSample.edgeSet (typedHost (es j.1) (root (es j.1) j.2))

def incidence (es : Forests n p) (j : Index es) : Finset (Key n) :=
  let vs := vertices (es j.1) (root (es j.1) j.2)
  StoredSample.edgeSet (typedPairs vs vs)

def eligible (es : Forests n p) (e : Key n) : Finset (Index es) :=
  (finiteIndex es).elems.filter (fun j => e ∈ incidence es j)

def controller (xs : List (Row n)) (hv : Valid xs) (zSeed : SeedData n)
    (es : Forests n p) (f h k s : ℕ) (eps : ℚ) :=
  let _ := indexEq es
  let _ := finiteIndex es
  fairRun xs hv zSeed (indices es) (eligible es) (host es) f h k s eps

attribute [local instance] Classical.propDecidable

theorem host_eq (es : Forests n p) :
    host es = CorrectedVoting.componentHost (family es) := by
  funext j
  obtain ⟨i,c⟩ := j
  unfold host
  rw [host_component]
  dsimp only
  erw [root_spec (es i) c]
  rfl

theorem incidence_spec (es : Forests n p) (j : Index es) (e : Key n) :
    e ∈ incidence es j ↔ ∃ d, (componentEmbedding (family es j.1) j.2).sym2Map d = e := by
  obtain ⟨u,v⟩ := e
  apply component_incidence
  intro w
  rw [vertices_component]
  erw [root_spec (es j.1) j.2]
  rfl

theorem eligible_eq (es : Forests n p) :
    eligible es = CorrectedVoting.componentEligible univ (family es) := by
  funext e
  ext j
  simp only [eligible,mem_filter,(finiteIndex es).complete,incidence_spec,
    CorrectedVoting.componentEligible,forestComponentIndices,mem_sigma,mem_univ,true_and]

theorem indices_length (es : Forests n (p+1)) :
    (indices es).length ≤ (p+1)*n := by
  have h := CorrectedVoting.component_index_card_le p (family es)
  rw [Fintype.card_fin] at h
  rw [← List.toFinset_card_of_nodup (indices_nodup es),StoredForestHosts.indices_univ,card_univ]
  exact h

end LightEFTSpanners.Raw.Hosts
