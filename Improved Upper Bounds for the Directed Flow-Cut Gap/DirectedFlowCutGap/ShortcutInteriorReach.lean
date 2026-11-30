import DirectedFlowCutGap.ShortcutReachability

/-! Nonempty walks with a permitted set of interior vertices. Adding one
permitted vertex admits a single split at that vertex. -/
namespace DirectedFlowCutGap.ShortcutInteriorReach

variable {V : Type*}

inductive Reach (G : Digraph V) (S : Finset V) : V → V → Prop
  | edge {s t : V} (arc : G.Adj s t) : Reach G S s t
  | join {s u t : V} (left : Reach G S s u) (allowed : u ∈ S)
      (right : Reach G S u t) : Reach G S s t

theorem mono {G : Digraph V} {A B : Finset V} {s t : V} (included : A ⊆ B) (path : Reach G A s t) :
    Reach G B s t := by
  induction path with
  | edge arc => exact .edge arc
  | join _ allowed _ left right => exact .join left (included allowed) right

@[simp] theorem empty_iff {G : Digraph V} {s t : V} : Reach G ∅ s t ↔ G.Adj s t := by
  constructor
  · intro path
    cases path with
    | edge arc => exact arc
    | join _ allowed _ => exact (Finset.notMem_empty _ allowed).elim
  · exact Reach.edge

private def withPivot (G : Digraph V) (S : Finset V) (k s t : V) : Prop :=
  Reach G S s t ∨ (Reach G S s k ∧ Reach G S k t)

private theorem joinPivot [DecidableEq V] {G : Digraph V} {S : Finset V} {s u t k : V}
    (allowed : u ∈ insert k S) (left : withPivot G S k s u) (right : withPivot G S k u t) :
    withPivot G S k s t := by
  rcases Finset.mem_insert.mp allowed with rfl | allowed
  · exact Or.inr ⟨left.elim id And.left, right.elim id And.right⟩
  rcases left with left | ⟨before, into⟩
  · rcases right with right | ⟨between, after⟩
    · exact Or.inl (.join left allowed right)
    · exact Or.inr ⟨.join left allowed between,after⟩
  · rcases right with right | ⟨_, after⟩
    · exact Or.inr ⟨before,.join into allowed right⟩
    · exact Or.inr ⟨before,after⟩

theorem insert_iff [DecidableEq V] {G : Digraph V} {S : Finset V} {s t k : V} :
    Reach G (insert k S) s t ↔ Reach G S s t ∨ (Reach G S s k ∧ Reach G S k t) := by
  change Reach G (insert k S) s t ↔ withPivot G S k s t
  constructor
  · intro path
    induction path with
    | edge arc => exact Or.inl (.edge arc)
    | join _ allowed _ left right => exact joinPivot allowed left right
  · rintro (path | ⟨left,right⟩)
    · exact mono (Finset.subset_insert _ _) path
    · exact .join (mono (Finset.subset_insert _ _) left) (Finset.mem_insert_self _ _)
        (mono (Finset.subset_insert _ _) right)

private theorem toRestrictedWalk {G : Digraph V} {S : Finset V} {s t u v : V}
    (path : Reach G S u v) (tail : u=s ∨ u∈S) (head : v=t ∨ v∈S) :
    Nonempty (DirectedWalk (ShortcutReachability.restricted G S s t) u v) := by
  induction path with
  | edge arc => exact ⟨.cons ⟨arc,tail,head⟩ (.refl _)⟩
  | join _ allowed _ left right =>
    obtain ⟨front⟩ := left tail (Or.inr allowed)
    obtain ⟨back⟩ := right (Or.inr allowed) head
    exact ⟨front.append back⟩

private theorem allowed_source {G : Digraph V} {S : Finset V} {s t u v : V}
    (walk : DirectedWalk (ShortcutReachability.restricted G S s t) u v) (distinct : u≠v) :
    u=s ∨ u∈S := by
  cases walk with
  | refl => exact (distinct rfl).elim
  | cons arc _ => exact arc.2.1

private theorem fromRestrictedWalk {G : Digraph V} {S : Finset V} {s t u v : V} (st : s≠t)
    (walk : DirectedWalk (ShortcutReachability.restricted G S s t) u v) :
    u=v ∨ Reach G S u v := by
  induction walk with
  | refl => exact Or.inl rfl
  | @cons u k v first rest ih =>
    apply Or.inr
    by_cases kt : k=v
    · subst v
      exact .edge first.1
    · have allowed : k∈S := by
        rcases first.2.2 with target | allowed
        · rcases allowed_source rest kt with source | allowed
          · exact (st (source.symm.trans target)).elim
          · exact allowed
        · exact allowed
      exact .join (.edge first.1) allowed (ih.resolve_left kt)

theorem restricted_iff [DecidableEq V] {G : Digraph V} {S : Finset V} {s t : V} (distinct : s≠t) :
    Reach G S s t ↔ Nonempty (SimplePath (ShortcutReachability.restricted G S s t) s t) := by
  rw [nonempty_simplePath_iff_directedWalk]
  constructor
  · exact fun path => toRestrictedWalk path (Or.inl rfl) (Or.inl rfl)
  · rintro ⟨walk⟩
    exact (fromRestrictedWalk distinct walk).resolve_left distinct

end DirectedFlowCutGap.ShortcutInteriorReach
