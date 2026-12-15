import OnlineReachabilityPreservers.CrestFlat
import OnlineReachabilityPreservers.LocalSourceCounting

/-! Restrict all comparisons to retained incidences, keeping the original
boundaries of the blocks. This includes the intermediate comparisons. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Crest
open Finset Comparison HalfCrossing Detour
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn
abbrev Cell (n p : ℕ) := Fin p × Fin n
variable {n p k W : ℕ} {src : Family n p} {S T : Finset (Cell n p)}

def fiber (S : Finset (Cell n p)) (i : Fin p) : Finset (Fin n) :=
  univ.filter fun x => (i,x) ∈ S

def view (src : Family n p) (S : Finset (Cell n p)) : Family n p :=
  fun i => (src i).filter fun x => decide (x ∈ fiber S i)

theorem fiber_mem {i : Fin p} {x : Fin n} : x ∈ fiber S i ↔ (i,x) ∈ S := by simp [fiber]
theorem view_sub (src : Family n p) (S : Finset (Cell n p)) (i : Fin p) :
    (view src S i).Sublist (src i) := List.filter_sublist

theorem view_mono (src : Family n p) (sub : S ⊆ T) (i : Fin p) :
    (view src S i).Sublist (view src T i) := by
  have eq : (view src T i).filter (fun x => decide (x ∈ fiber S i)) = view src S i := by
    unfold view
    rw [List.filter_filter]
    congr 1
    funext x
    by_cases on : (i,x) ∈ S
    · simp [fiber_mem,on,sub on]
    simp [fiber_mem,on]
  rw [← eq]
  exact List.filter_sublist

/-- The off-row walk runs from the later endpoint y to the earlier x. -/
def Back (src : Family n p) (W k : ℕ) (S : Finset (Cell n p)) (i : Fin p) (x y : Fin n) :=
  Before (view src S) i x y ∧ block src W i x < block src W i y ∧
    ∃ a, Route (view src S) y x a ∧ a.Nodup ∧ i ∉ a ∧ a.length ≤ k-4

theorem Back.mono {i : Fin p} {x y : Fin n} (h : Back src W k S i x y)
    (ss : ∀ i, (src i).Nodup) (sub : S ⊆ T) : Back src W k T i x y := by
  obtain ⟨b,lt,a,r,nd,off,len⟩ := h
  have simple (j) := (view_sub src T j).nodup (ss j)
  exact ⟨listBefore_of_sublist (simple i) (view_mono src sub i) b,lt,a,
    r.lift simple (view_mono src sub),nd,off,len⟩

theorem split (ss : ∀ i, (src i).Nodup) (ok : HalfBridgeFree (Before src) k)
    (lo : 6 ≤ k) (safe : ∀ i x y, ¬ Back src W k S i x y) :
    HalfBridgeFree (Before (marked src W (fiber S))) k := by
  let J := ListBlockIndex src W
  let parent (j : J) := j.fst
  let pieces := marked src W (fiber S)
  let rows := view src S
  have sub (j : J) : (pieces j).Sublist (splitListPaths src W j) := List.filter_sublist
  have inside (j : J) : (pieces j).Sublist (rows (parent j)) :=
    List.Sublist.filter _ (show (splitListPaths src W j).Sublist (src j.fst) from List.filter_sublist)
  have free : HalfBridgeFree (Before rows) k :=
    localOrderAdmissible_of_sublist (half := true) ss (view_sub src S) ok
  have mono : Monotone parent := block_parent_mono (fun i => (src i).toFinset) W
  refine Splice.project parent mono (fun i => (view_sub src S i).nodup (ss i)) inside
    (fun {i j} ne same {_} l r =>
      splitListPaths_disjoint ne same ((sub i).subset l) ((sub j).subset r)) ?_ free lo ?_
  · intro i j ne same
    have pass {x y} (l : x ∈ pieces i) (r : y ∈ pieces j) :=
      listBefore_sublist_iff (ss (parent i)) (view_sub src S (parent i))
        ((inside i).subset l) (show y ∈ rows (parent i) by rw [same]; exact (inside j).subset r)
    rcases contiguousBlocks_separated ne same with sep|sep
    · exact Or.inl fun {_ _} l r => (pass l r).mpr (sep ((sub i).subset l) ((sub j).subset r))
    exact Or.inr fun {_ _} l r =>
      (listBefore_sublist_iff (ss (parent i)) (view_sub src S (parent i))
        (by rw [same]; exact (inside j).subset r) ((inside i).subset l)).mpr
        (sep ((sub i).subset l) ((sub j).subset r))
  intro i j x y a same left right rev path clean other len
  rcases i with ⟨i,u⟩
  rcases j with ⟨j,v⟩
  change i = j at same
  subst j
  obtain ⟨_,ey,_⟩ := mem_marked.mp left
  obtain ⟨_,ex,_⟩ := mem_marked.mp right
  have old : Before src i x y := listBefore_of_sublist (ss i) (view_sub src S i) rev
  have weak : block src W i x ≤ block src W i y := Nat.div_le_div_right old.2.2.le
  rcases weak.eq_or_lt with eq|lt
  · exact congrArg (fun z => (⟨i,z⟩ : J)) (Fin.ext (ey.symm.trans (eq.symm.trans ex)))
  exact (safe i x y ⟨rev,lt,a,path,clean,other,len⟩).elim

end OnlineReachabilityPreservers.Crest
