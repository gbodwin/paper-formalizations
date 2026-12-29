import UniqueShortestPaths.Geometry
import UniqueShortestPaths.FigureEight

/-! The distinction in v3 pp. 7–8 between one direction per word and both
directions after a vertex projection. No assertion about surface type is
inferred merely from failure of undirected strong metrizability. -/
noncomputable section
namespace UniqueShortestPaths.Directions
open Set Surface List
open scoped Classical
universe u v w
variable {I : Type u} {V : Type v} {P : I → Path V}

def Choice (P Q : I → Path V) := ∀ i, Q i = P i ∨ Q i = (P i).reverse
def Clash (T : Set (Path V)) := ∃ p ∈ T, p.reverse ∈ T ∧ p ≠ p.reverse

variable [Fintype V]

def AllStrong (P : I → Path V) := ∀ Q, Choice P Q → Strong Q

omit [Fintype V] in
theorem choose_together {T : Set (Path V)} (h : T ⊆ saturate (range P)) (hn : ¬ Clash T) :
    ∃ Q, Choice P Q ∧ T ⊆ range Q := by
  let Q := fun i => if P i ∈ T then P i else (P i).reverse
  refine ⟨Q,fun i => by unfold Q; split <;> simp,?_⟩
  intro p hp
  rcases h hp with ⟨i,e⟩ | ⟨i,e⟩
  · exact ⟨i,by simp [Q,e,hp]⟩
  refine ⟨i,?_⟩
  by_cases hr : p.reverse ∈ T
  · have he : p = p.reverse := by_contra fun ne => hn ⟨p,hp,hr,ne⟩
    simp [Q,e,← he]
  simp [Q,e,hr]

theorem clash_of_source {T : Set (Path V)} (ha : AllStrong P)
    (h : T ⊆ saturate (range P)) (hn : ¬ SetStrong T) : Clash T := by
  by_contra hc
  obtain ⟨Q,hq,ht⟩ := choose_together h hc
  exact hn (theorem_1_4 ((strong_range Q).mpr (ha Q hq)) (.subset .refl ht))

omit [Fintype V] in
private theorem ordered {l : List V} (h : l.Nodup) {a b : V}
    (ha : [a,b] <+ l) (hb : [b,a] <+ l) : False := by
  induction l with
  | nil => simp at ha
  | cons c l ih =>
    rcases sublist_cons_iff.mp ha with hx|⟨r,he,hr⟩
    · rcases sublist_cons_iff.mp hb with hy|⟨r,he,hr⟩
      · exact ih h.of_cons hx hy
      obtain ⟨rfl,rfl⟩ := cons.inj he
      exact h.notMem (hx.subset (by simp))
    obtain ⟨rfl,rfl⟩ := cons.inj he
    rcases sublist_cons_iff.mp hb with hy|⟨s,hs,ht⟩
    · exact h.notMem (hy.subset (by simp))
    obtain ⟨rfl,rfl⟩ := cons.inj hs
    exact h.notMem (mem_of_cons_sublist hr)

omit [Fintype V] in
private theorem ends {p : Path V} (hne : p.source ≠ p.target) :
    [p.source,p.target] <+ p.nodes := by
  cases p with
  | last => exact (hne rfl).elim
  | step a q => exact (singleton_sublist.mpr q.target_mem).cons_cons a

omit [Fintype V] in
private theorem flip_impossible {r p q : Path V} (hr : r.Simple)
    (hp : p.nodes <:+: r.nodes) (hq : q.nodes <:+: r.reverse.nodes)
    (hs : p.source = q.source) (ht : p.target = q.target) (hn : p.source ≠ p.target) : False := by
  have k := (ends (p := q) (by rwa [← hs,← ht])).trans hq.sublist
  have k' : [p.target,p.source] <+ r.nodes := by
    simpa [hs,ht] using k.reverse
  exact ordered hr ((ends hn).trans hp.sublist) k'

theorem regular (ha : AllStrong P) : (∀ i, (P i).Simple) ∧ Consistent (both P) := by
  have hs := (strong_regular (ha P (fun _ => .inl rfl))).1
  refine ⟨hs,?_⟩
  rintro ⟨b,i⟩ ⟨c,j⟩ p q hp hq hx hy hn
  by_cases h : i = j
  · subst j
    by_cases e : b = c
    · subst c
      exact (strong_regular (ha (fun k => both P (b,k))
        (fun k => by cases b <;> simp [both]))).2 i i p q hp hq hx hy hn
    cases b <;> cases c
    · exact (e rfl).elim
    · exact (flip_impossible (hs i) hp hq hx hy hn).elim
    · exact (flip_impossible (hs i) hq hp hx.symm hy.symm (by rwa [← hx,← hy])).elim
    exact (e rfl).elim
  let Q := fun k => both P ((if k = i then b else c),k)
  have hh := (strong_regular (ha Q (fun k => by
    unfold Q; split <;> cases b <;> cases c <;> simp [both]))).2
  exact hh i j p q (by simpa [Q] using hp) (by simpa [Q,Ne.symm h] using hq) hx hy hn

/-- Every projected directed obstruction inside the doubled system
must use a word in two directions when every single choice works. -/
theorem forced {J U E X : Type w} [TopologicalSpace X] {A B : J → Path U}
    (ha : AllStrong P) (d : Decomposition J U E X) (ho : d.Directed A B)
    (f : U → V) (hd : imagePaths A f ≠ imagePaths B f)
    (hi : imagePaths A f ⊆ saturate (range P)) : Clash (imagePaths A f) :=
  clash_of_source ha hi fun hs => (d.directed ho f hs hd).1 .refl

/-- In particular an original oriented obstruction whose colorful
faces are distinct up to reversal cannot have this phenomenon. -/
theorem original {J E X : Type*} [TopologicalSpace X] {A B : J → Path V}
    (ha : AllStrong P) (d : Decomposition J V E X) (ho : d.Directed A B)
    (hd : saturate (range A) ≠ saturate (range B)) (hi : range A ⊆ saturate (range P))
    (one : ∀ i j, A i = (A j).reverse → i = j) : False := by
  have hn : ¬ SetStrong (range A) :=
    geometry_1_8 d ho (fun e => hd (congrArg saturate e)) (.inl .refl)
  obtain ⟨p,⟨i,hi'⟩,⟨j,hj⟩,hne⟩ := clash_of_source ha hi hn
  have eq : A j = (A i).reverse := by rw [hi',hj]
  rw [one j i eq,hi'] at hj
  exact hne hj

variable [Fintype I]

/-- The exact projection alternative. On regular input the obstruction
source can always be oriented. Its colorful projection lies in the
doubled system, and distinctness survives even modulo reversal. -/
theorem projected (hs : ∀ i, (P i).Simple) (hc : Consistent (both P)) :
    ¬ UndirectedStrong P ↔
    ∃ (J U E X : Type (max u v)) (_ : TopologicalSpace X) (A B : J → Path U)
      (d : Decomposition J U E X) (f : U → V),
      d.Directed A B ∧ saturate (range A) ≠ saturate (range B) ∧
      saturate (imagePaths A f) ≠ saturate (imagePaths B f) ∧
      imagePaths A f ⊆ saturate (range P) := by
  constructor
  · intro hn
    obtain ⟨g,f,hd,hne,hsub⟩ := reverse_1_13 hs hc hn
    have h := g.ordered_surface
    exact ⟨g.Faces,g.Vertices,Dart g.P,g.Space,inferInstance,_,_,
      g.cells.asDecomposition h.1,f,g.cells.recover h,hd,hne,hsub⟩
  rintro ⟨J,U,E,X,_,A,B,d,f,ho,_,hd,hi⟩ h
  exact (d.directed ho f ((u_range P).mpr h) (fun e => hd (congrArg saturate e))).1
    (.subset .refl hi)

omit [Fintype I] [Fintype V] in
theorem directional {Q : I → Path V} (hs : ∀ i, (P i).Simple)
    (hc : Consistent (both P)) (h : Choice P Q) :
    (∀ i, (Q i).Simple) ∧ Consistent Q := by
  have k (i) : ∃ j, Q i = both P j := by
    rcases h i with e|e
    · exact ⟨(false,i),e⟩
    exact ⟨(true,i),e⟩
  choose j hj using k
  constructor
  · intro i
    rcases h i with e|e <;> simp [e,hs]
  intro i l p q hp hq
  rw [hj] at hp hq
  exact hc (j i) (j l) p q hp hq

/-- No choice fails iff there is no projected directed obstruction
inside any such choice. A projection is permitted here. -/
theorem single_test (hs : ∀ i, (P i).Simple) (hc : Consistent (both P)) :
    AllStrong P ↔ ∀ Q, Choice P Q → AvoidsDirectedSurfaces.{v,max u v} (range Q) := by
  refine ⟨fun h Q hq => ((geometry_1_10 Q).mp (h Q hq)).2.2,?_⟩
  intro h Q hq
  have hr := directional hs hc hq
  exact (geometry_1_10 Q).mpr ⟨hr.1,hr.2,h Q hq⟩

theorem mixed_projection (ha : AllStrong P) (hn : ¬ UndirectedStrong P) :
    ∃ (J U E X : Type (max u v)) (_ : TopologicalSpace X) (A B : J → Path U)
      (d : Decomposition J U E X) (f : U → V),
      d.Directed A B ∧ saturate (range A) ≠ saturate (range B) ∧
      saturate (imagePaths A f) ≠ saturate (imagePaths B f) ∧
      imagePaths A f ⊆ saturate (range P) ∧ Clash (imagePaths A f) := by
  have hr := regular ha
  obtain ⟨J,U,E,X,t,A,B,d,f,ho,hd,hne,hi⟩ := (projected hr.1 hr.2).mp hn
  exact ⟨J,U,E,X,t,A,B,d,f,ho,hd,hne,hi,
    forced ha d ho f (fun e => hne (congrArg saturate e)) hi⟩

open FigureEight in
theorem figure_eight :
    ∃ (J U E X : Type) (_ : TopologicalSpace X) (A B : J → Path U)
      (d : Decomposition J U E X) (f : U → FigureEight.V),
      d.Directed A B ∧ saturate (range A) ≠ saturate (range B) ∧
      saturate (imagePaths A f) ≠ saturate (imagePaths B f) ∧
      imagePaths A f ⊆ saturate (range colorful) ∧ Clash (imagePaths A f) :=
  mixed_projection (P := colorful) oriented impossible

end UniqueShortestPaths.Directions
