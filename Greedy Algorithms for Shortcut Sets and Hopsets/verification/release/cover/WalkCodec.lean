import Classification
import GivenNativeCover
namespace ShortcutRAM.Components
open GreedyShortcuts ChainCoverFlow ChainCoverFlow.SparseInput DirectedPaths CanonicalSegments ChainUnion ChainCover
open LinearDistancePreservers.ConsistentTiebreaking
variable {n ell a b : ℕ} {es ds : List (ℕ × ℕ)} {s t : Fin n} {xs : List ℕ}

def Rel (es : List (ℕ × ℕ)) (a b : ℕ) := (a,b) ∈ es
def InRange (n : ℕ) (es : List (ℕ × ℕ)) := ∀ e ∈ es, e.1<n ∧ e.2<n
abbrev Native (n : ℕ) (es : List (ℕ × ℕ)) := edgeGraph (originalEdges n es)

theorem pack_walk (q : DWalk s t) (h : Allowed (Native n es) q) :
    ∃ xs, Walk (Rel es) s.val t.val xs ∧ ∀ u ∈ q.support, u.val ∈ xs ∨ u.val=t.val := by
  induction q with
  | nil => exact ⟨[],.stop _,by simp⟩
  | cons e q ih =>
    obtain ⟨a,b⟩ := (allowed_cons _ e q).mp h
    obtain ⟨ys,w,p⟩ := ih b
    refine ⟨_,.step (mem_originalEdges.mp a).1 w,?_⟩
    intro u hu
    rw [SimpleGraph.Walk.support_cons,List.mem_cons] at hu
    rcases hu with rfl|hu
    · exact Or.inl (by simp)
    exact (p u hu).imp_left (List.mem_cons_of_mem _)

theorem unpack_walk (hr : InRange n es) (w : Walk (Rel es) a b xs) (ha : a<n) :
    ∃ (hb : b<n) (q : DWalk (⟨a,ha⟩ : Fin n) ⟨b,hb⟩), Allowed (Native n es) q ∧
      ∀ u : Fin n, u.val ∈ xs ∨ u.val=b → u ∈ q.support := by
  induction w with
  | stop a =>
    refine ⟨ha,.nil,allowed_nil _ _,?_⟩
    intro u h;exact List.mem_singleton.mpr (Fin.ext (by simpa using h))
  | @step x y z tail e _ ih =>
    have hy := (hr _ e).2
    obtain ⟨hz,q,ok,cov⟩ := ih hy
    by_cases eq : x=y
    · subst y
      refine ⟨hz,q,ok,fun u h => ?_⟩
      rcases h with h|h
      · rcases List.mem_cons.mp h with e|h
        · have hu : u = ⟨x,ha⟩ := Fin.ext e
          rw [hu];simp
        exact cov u (Or.inl h)
      exact cov u (Or.inr h)
    have ne : (⟨x,ha⟩ : Fin n) ≠ ⟨y,hy⟩ := fun h => eq (congrArg Fin.val h)
    have adj : (⊤ : SimpleGraph (Fin n)).Adj ⟨x,ha⟩ ⟨y,hy⟩ := by simpa using ne
    refine ⟨hz,.cons adj q,(allowed_cons _ adj q).mpr ⟨mem_originalEdges.mpr ⟨e,ne⟩,ok⟩,?_⟩
    intro u h
    rw [SimpleGraph.Walk.support_cons,List.mem_cons]
    rcases h with h|h
    · rcases List.mem_cons.mp h with e|h
      · exact Or.inl (Fin.ext e)
      exact Or.inr (cov u (Or.inl h))
    exact Or.inr (cov u (Or.inr h))

theorem convert_reach (hr : InRange n es) (r : Reaches (Rel es) s.val t.val) :
    Reachable (Native n es) s t := by
  obtain ⟨_,w⟩ := r
  obtain ⟨_,q,h,_⟩ := unpack_walk hr w s.isLt
  exact ⟨q,h⟩

theorem compile_reach (r : Reachable (Native n es) s t) :
    Reaches (Rel es) s.val t.val := by
  obtain ⟨q,h⟩ := r
  obtain ⟨_,w,_⟩ := pack_walk q h
  exact ⟨_,w⟩

end ShortcutRAM.Components
