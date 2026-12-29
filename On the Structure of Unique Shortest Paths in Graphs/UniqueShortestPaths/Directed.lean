import UniqueShortestPaths.Sew
import UniqueShortestPaths.Subsystem

/-! Directed forbidden systems at the level of finite polygon gluings.
The paths on the surface use the corner quotient, not the auxiliary
labels used to specify lengths and matchings. No topology axiom. -/
noncomputable section
namespace UniqueShortestPaths
open scoped Classical
universe u v w
variable {V : Type v} {I : Type u}

structure Gluing (V : Type v) where
  Faces : Type u
  finite : Fintype Faces
  inhabited : Nonempty Faces
  P : Faces → Path V
  Q : Faces → Path V
  pairing : Pairing P Q
  connected : pairing.Connected

attribute [instance] Gluing.finite Gluing.inhabited

namespace Gluing
abbrev Vertices (g : Gluing V) := g.pairing.Vertex
def colorful (g : Gluing V) := readFaces g.P g.pairing.left
def gray (g : Gluing V) := readFaces g.Q g.pairing.right

theorem incidences (g : Gluing V) : Nonempty (Pairing g.colorful g.gray) :=
  ⟨g.pairing.lifted⟩

theorem images (g : Gluing V) :
    imagePaths g.colorful g.pairing.project = Set.range g.P ∧
    imagePaths g.gray g.pairing.project = Set.range g.Q :=
  ⟨congrArg Set.range (funext g.pairing.left_image),
   congrArg Set.range (funext g.pairing.right_image)⟩

theorem different {W : Type w} (g : Gluing V) (f : g.Vertices → W)
    (h : imagePaths g.colorful f ≠ imagePaths g.gray f) :
    Set.range g.colorful ≠ Set.range g.gray := by
  intro he
  apply h
  change Set.range ((fun p : Path _ => p.relabel f) ∘ g.colorful) =
    Set.range ((fun p : Path _ => p.relabel f) ∘ g.gray)
  rw [Set.range_comp,Set.range_comp,he]
end Gluing

variable [Fintype I] [Fintype V] {P : I → Path V}

/-- Each gray face projects outside the *entire* prescribed path set.
Selecting a single component therefore needs no shadow-safety assumption. -/
theorem sew_witness (hs : ∀ i, (P i).Simple) (hc : Consistent P) (hn : ¬ Strong P) :
    ∃ g : Gluing.{max u v,v} V, Set.range g.P ⊆ Set.range P ∧
      ∀ i, g.Q i ∉ Set.range P := by
  obtain ⟨n,k,Q,hi,hq,he⟩ := paired_faces hs hn
  let A := fun x => P (k x)
  obtain ⟨m,hm⟩ := match_occurrences (P := A) (Q := Q)
    (fun x => Path.simple_proper (hs _)) (fun x => (hq x).proper) he
  let b : Pairing A Q :=
    ⟨fun i => (hq i).start.symm,fun i => (hq i).finish.symm,m,hm⟩
  obtain ⟨B,hB,hne,hconn⟩ := b.component
  let g : Gluing.{max u v,v} V := ⟨B,inferInstance,hne.to_subtype,
    fun i => A i.val,fun i => Q i.val,b.restrict B hB,hconn⟩
  refine ⟨g,?_,fun i => (hq i.val).fresh hs hc⟩
  rintro p ⟨i,rfl⟩
  exact ⟨k i.val,rfl⟩

theorem reverse_1_10 (hs : ∀ i, (P i).Simple) (hc : Consistent P) (hn : ¬ Strong P) :
    ∃ (g : Gluing.{max u v,v} V) (f : g.Vertices → V),
      Set.range g.colorful ≠ Set.range g.gray ∧
      imagePaths g.colorful f ≠ imagePaths g.gray f ∧
      imagePaths g.colorful f ⊆ Set.range P := by
  obtain ⟨g,hp,hq⟩ := sew_witness hs hc hn
  have hd : imagePaths g.colorful g.pairing.project ≠ imagePaths g.gray g.pairing.project := by
    rw [g.images.1,g.images.2]
    intro he
    obtain ⟨i⟩ := g.inhabited
    exact hq i (hp (he.symm ▸ Set.mem_range_self i))
  refine ⟨g,_,g.different _ hd,hd,?_⟩
  rwa [g.images.1]

def AvoidsGluings (S : Set (Path V)) :=
  ∀ (U : Type v) (g : Gluing.{u,v} U) (f : g.Vertices → V),
    imagePaths g.colorful f ≠ imagePaths g.gray f →
    ¬ Subsystem S (imagePaths g.colorful f) ∧ ¬ Subsystem S (imagePaths g.gray f)

/-- Both implications with polygonal incidence and cyclic vertex links.
No equivalence with a topological definition of cell decomposition is assumed. -/
theorem directed_gluings (P : I → Path V) :
    Strong P ↔ (∀ i, (P i).Simple) ∧ Consistent P ∧
      AvoidsGluings.{max u v,v} (Set.range P) := by
  constructor
  · intro h
    exact ⟨(strong_regular h).1,(strong_regular h).2,fun _ g f =>
      forward_1_10 g.pairing.lifted f ((strong_range P).mpr h)⟩
  rintro ⟨hs,hc,ha⟩
  by_contra hn
  obtain ⟨g,f,_,hd,hsub⟩ := reverse_1_10 hs hc hn
  exact (ha V g f hd).1 (Subsystem.refl.subset hsub)

end UniqueShortestPaths
