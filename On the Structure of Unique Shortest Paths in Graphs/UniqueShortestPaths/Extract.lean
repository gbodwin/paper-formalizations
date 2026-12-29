import UniqueShortestPaths.WeakFaces
import UniqueShortestPaths.Nonoriented

/-! Extract the two obstruction records from topological face readings.
Index the faces of each color by the endpoint pairs (Definition 1.7(3)).
An edge is an individual cell. Its endpoints need not identify it. -/
noncomputable section
namespace UniqueShortestPaths.Surface
open Set
open scoped Classical
variable {J V E X : Type*} [TopologicalSpace J] [DiscreteTopology J] [TopologicalSpace X]

/-- The two local sides of every marked edge have opposite colors.
Only the weak topology on one of the two families of faces is needed. -/
structure Board (P Q : J → Path V) (E X : Type*) [TopologicalSpace X] where
  F : J → C(Disk,X)
  G : J → C(Disk,X)
  mark : E → X
  left : Dart P → E
  right : Dart Q → E
  arc : ∀ i, left (.inl i) = right (.inl i)
  weak : WeakFaces F
  colorful : Interiors F
  gray : Interiors G
  front : ∀ e, OneSide (patch F) (mark e)
  back : ∀ e, OneSide (patch G) (mark e)
  readF : Reading F mark left
  readG : Reading G mark right

def ends (P : J → Path V) : Dart P → V × V
  | .inl i => ((P i).target,(P i).source)
  | .inr s => label P s

namespace Board
variable {P Q : J → Path V} (b : Board P Q E X)

/-- Ordered boundary traversal, after reversing the gray readings.
A common direction on each geometric edge records the induced direction
from the colorful side. This is separate from the local coloring test. -/
def Directed : Prop :=
  ∃ dir : E → V × V, (∀ d, ends P d = dir (b.left d)) ∧
    (∀ d, ends Q d = dir (b.right d))

def Undirected : Prop :=
  ∃ dir : E → V × V, (∀ d, Unordered (ends P d) (dir (b.left d))) ∧
    (∀ d, Unordered (ends Q d) (dir (b.right d)))

omit [DiscreteTopology J] in
theorem forget (h : b.Directed) : b.Undirected := by
  obtain ⟨dir,hp,hq⟩ := h
  exact ⟨dir,fun d => .inl (hp d),fun d => .inl (hq d)⟩

variable [T2Space X] [CompactSpace X]

theorem matchOrdinary :
    ∃ m : Side P ≃ Side Q, ∀ s, b.left (.inr s) = b.right (.inr (m s)) := by
  let _ : Finite J := b.weak.finite
  have hl := b.readF.bijective b.colorful b.front
  have hr := b.readG.bijective b.gray b.back
  have ex (s : Side P) : ∃ t : Side Q, b.left (.inr s) = b.right (.inr t) := by
    obtain ⟨i|t,h⟩ := hr.2 (b.left (.inr s))
    · exact (Sum.inl_ne_inr (hl.1 ((b.arc i).trans h))).elim
    exact ⟨t,h.symm⟩
  choose m hm using ex
  have hi : Function.Injective m := by
    intro s t he
    exact Sum.inr.inj (hl.1 ((hm s).trans (he.symm ▸ (hm t).symm)))
  have hs : Function.Surjective m := by
    intro t
    obtain ⟨i|s,h⟩ := hl.2 (b.right (.inr t))
    · exact (Sum.inl_ne_inr (hr.1 ((b.arc i).symm.trans h))).elim
    exact ⟨s,Sum.inr.inj (hr.1 ((hm s).symm.trans h))⟩
  exact ⟨Equiv.ofBijective m ⟨hi,hs⟩,hm⟩

theorem extract (h : b.Directed) : Nonempty (Pairing P Q) := by
  obtain ⟨m,hm⟩ := b.matchOrdinary
  obtain ⟨dir,hp,hq⟩ := h
  have eq (d t) (he : b.left d = b.right t) : ends P d = ends Q t :=
    (hp d).trans ((congrArg dir he).trans (hq t).symm)
  exact ⟨fun i => (Prod.mk.inj (eq _ _ (b.arc i))).2,
    fun i => (Prod.mk.inj (eq _ _ (b.arc i))).1,m,fun s => eq _ _ (hm s)⟩

theorem extractU (h : b.Undirected) : Nonempty (UPairing P Q) := by
  obtain ⟨m,hm⟩ := b.matchOrdinary
  obtain ⟨dir,hp,hq⟩ := h
  have eq (d t) (he : b.left d = b.right t) : Unordered (ends P d) (ends Q t) := by
    have k := hp d
    rw [he] at k
    rcases k with e|e <;> rcases hq t with f|f <;> simp [Unordered,e,f]
  refine ⟨fun i => ?_,m,fun s => eq _ _ (hm s)⟩
  rcases eq _ _ (b.arc i) with e|e
  · exact .inl (congrArg Prod.swap e)
  exact .inr (congrArg Prod.swap e)

variable {W : Type*} [Fintype W] {S : Set (Path W)}

theorem directed_exclusion (h : b.Directed) (f : V → W) (hs : SetStrong S)
    (hd : imagePaths P f ≠ imagePaths Q f) :
    ¬ Subsystem S (imagePaths P f) ∧ ¬ Subsystem S (imagePaths Q f) := by
  let _ := b.weak.finite
  let _ := Fintype.ofFinite J
  exact forward_1_10 (b.extract h).some f hs hd

theorem undirected_exclusion (h : b.Undirected) (f : V → W)
    (hs : SetStrong (saturate S)) (hd : saturate (imagePaths P f) ≠ saturate (imagePaths Q f)) :
    ¬ USubsystem S (imagePaths P f) ∧ ¬ USubsystem S (imagePaths Q f) := by
  let _ := b.weak.finite
  let _ := Fintype.ofFinite J
  exact forward_1_13 (b.extractU h).some f hs hd

theorem forbidden [Fintype V] (h : b.Directed) (hd : range P ≠ range Q) {T : Set (Path V)}
    (hs : Subsystem T (range P) ∨ Subsystem T (range Q)) : ¬ SetStrong T := by
  let _ := b.weak.finite
  let _ := Fintype.ofFinite J
  exact theorem_1_8 (b.extract h).some hd hs

end Board
end UniqueShortestPaths.Surface
