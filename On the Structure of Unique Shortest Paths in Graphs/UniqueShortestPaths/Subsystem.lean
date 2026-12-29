import UniqueShortestPaths.Contraction
import UniqueShortestPaths.Match

/-! Definitions 1.1–1.3. Use sets of nonempty paths in a common ambient
vertex type. Vertices removed from the ground set remain isolated.
Path removal can delete a whole subfamily. A node
deletion discards any empty sequences, equivalently removing those
singleton paths first. -/
noncomputable section
namespace UniqueShortestPaths
open scoped Classical
variable {I U V : Type*}

inductive Subsystem (S : Set (Path V)) : Set (Path V) → Prop
  | refl : Subsystem S S
  | subset {A B} : Subsystem S A → B ⊆ A → Subsystem S B
  | split {A} {p q r : Path V} : Subsystem S A → r ∈ A →
      p.target = q.source → q.join p = r → 1 < p.nodes.length → 1 < q.nodes.length →
      Subsystem S (insert p (insert q (A \ {r})))
  | delete {A} (v : V) : Subsystem S A →
      Subsystem S {q | ∃ p ∈ A, Path.omitNode v p = q.nodes}

theorem Path.join_suffix (p q : Path V) :
    (q.join p).nodes = p.nodes.dropLast ++ q.nodes := by
  induction p with
  | last => simp [Path.nodes,Path.join]
  | step a p ih =>
    simp only [Path.nodes,Path.join, List.dropLast_cons_of_ne_nil p.nodes_ne_nil,
      List.cons_append,ih]

variable [Fintype V]
def SetStrong (S : Set (Path V)) := ∃ E w, ∀ p ∈ S, p.Optimal E w

theorem strong_range (P : I → Path V) : SetStrong (Set.range P) ↔ Strong P := by
  constructor
  · rintro ⟨E,w,h⟩
    exact ⟨E,w,fun i => h _ ⟨i,rfl⟩⟩
  rintro ⟨E,w,h⟩
  refine ⟨E,w,?_⟩
  rintro _ ⟨i,rfl⟩
  exact h i

theorem theorem_1_4 {S A : Set (Path V)} (hs : SetStrong S)
    (ha : Subsystem S A) : SetStrong A := by
  induction ha with
  | refl => exact hs
  | subset _ h ih =>
    obtain ⟨E,w,hw⟩ := ih
    exact ⟨E,w,fun q hq => hw _ (h hq)⟩
  | @split A p q r _ hr he hj _ _ ih =>
    obtain ⟨E,w,hw⟩ := ih
    refine ⟨E,w,?_⟩
    rintro x (h|h|hx)
    · change x = p at h
      subst x
      exact (hw r hr).prefix ⟨q.nodes.tail,by rw [← hj,Path.join_nodes p q he]⟩
    · change x = q at h
      subst x
      exact (hw r hr).segment ⟨p.nodes.dropLast,[],by simp [← hj, Path.join_suffix]⟩
    exact hw x hx.1
  | delete v _ ih =>
    obtain ⟨E,w,hw⟩ := ih
    refine ⟨Path.contract E w v,Path.toll E w v,?_⟩
    rintro q ⟨p,hp,he⟩
    exact Path.Optimal.delete p (hw p hp) q he

variable [Fintype I] {P Q : I → Path U} {S : Set (Path V)}

theorem forward_1_10 (b : Pairing P Q) (f : U → V) (hs : SetStrong S)
    (hd : imagePaths P f ≠ imagePaths Q f) :
    ¬ Subsystem S (imagePaths P f) ∧ ¬ Subsystem S (imagePaths Q f) :=
  ⟨fun h => b.obstruction f hd ((strong_range _).mp (theorem_1_4 hs h)),
   fun h => b.swap.obstruction f (Ne.symm hd) ((strong_range _).mp (theorem_1_4 hs h))⟩

theorem theorem_1_8 {A B : I → Path V} (b : Pairing A B)
    (hd : Set.range A ≠ Set.range B)
    (h : Subsystem S (Set.range A) ∨ Subsystem S (Set.range B)) : ¬ SetStrong S := by
  intro hs
  have he := forward_1_10 b id hs (by simpa [imagePaths] using hd)
  simp only [imagePaths,Path.relabel_id] at he
  exact h.elim he.1 he.2
end UniqueShortestPaths
