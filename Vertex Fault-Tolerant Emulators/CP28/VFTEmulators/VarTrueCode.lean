import VFTEmulators.VarCompression
namespace VFTEmulators.Length
open Live Finset
open scoped ENNReal Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] [protocol : PathRule V] {k d : ℕ}
  (X : Input V) (f b : ℕ) (hd : 0 < d) (t : Tape V d k) {e : Sym2 V}

def var_turn := step X.G (undirected X.W) f (2*k-1) (selectedPaths b k d (full hd t))
def var_pre (e : Sym2 V) := var_state X f b hd t (X.past e)
def var_Can (e : Sym2 V) :=
  forces X.G (var_pre X f b hd t e).2 (undirected X.W) f (2*k-1) (orientation e).1 (orientation e).2
def var_faults (e : Sym2 V) := if h : ∃ F, var_Can X f b hd t e F then h.choose else ∅

theorem var_bounds (l : List (Sym2 V)) (u : State V) :
    u.1.toFinset ⊆ (l.foldl (var_turn X f b hd t) u).1.toFinset ∧
    (l.foldl (var_turn X f b hd t) u).1.toFinset ⊆ u.1.toFinset ∪ l.toFinset ∧
    (u.1.toFinset ⊆ u.2 → (l.foldl (var_turn X f b hd t) u).1.toFinset ⊆ (l.foldl (var_turn X f b hd t) u).2) := by
  induction l generalizing u with
  | nil => simp
  | cons e l ih =>
    rw [List.foldl_cons]
    obtain ⟨lo,hi,var_sub⟩ := ih (var_turn X f b hd t u e)
    refine ⟨Subset.trans ?_ lo,hi.trans ?_,fun h => var_sub ?_⟩ <;>
      unfold var_turn step <;> dsimp only <;> split <;> (try simp) <;> grind

theorem var_sub (l : List (Sym2 V)) :
    (var_state X f b hd t l).1.toFinset ⊆ l.toFinset ∧ (var_state X f b hd t l).1.toFinset ⊆ (var_state X f b hd t l).2 := by
  obtain ⟨_,h,k⟩ := var_bounds X f b hd t l ([],∅)
  exact ⟨by simpa [var_state,var_turn] using h,k (by simp)⟩

theorem var_input (h : e ∈ var_span X f b hd t) : e ∈ X.G :=
  ((ordered X.G X.W).2.2 e).mp (List.mem_toFinset.mp ((var_sub X f b hd t _).1 h))

theorem var_inj : Set.InjOn X.rank ↑(var_span X f b hd t) :=
  fun _ ha _ _ eq => (List.idxOf_inj (((ordered X.G X.W).2.2 _).mpr (var_input X f b hd t ha))).mp eq

theorem var_viewAt (he : e ∈ X.G) :
    (∀ a, a ∈ (var_pre X f b hd t e).1.toFinset ↔ a ∈ var_span X f b hd t ∧ X.rank a < X.rank e) ∧
    (e ∈ var_span X f b hd t ↔ ∃ F, var_Can X f b hd t e F) := by
  obtain ⟨r,eq,ne,nr,lt,_⟩ := X.splitAt he
  have whole : var_state X f b hd t X.order = r.foldl (var_turn X f b hd t) (var_turn X f b hd t (var_pre X f b hd t e) e) := by
    rw [eq]; simp [var_state,var_turn,List.foldl_append,var_pre]
  have m := (var_sub X f b hd t (X.past e)).1
  change (var_pre X f b hd t e).1.toFinset ⊆ _ at m
  have cut := var_bounds X f b hd t (e :: r) (var_pre X f b hd t e)
  have var_post := var_bounds X f b hd t r (var_turn X f b hd t (var_pre X f b hd t e) e)
  have dis := (List.nodup_append.mp (show (X.past e ++ e :: r).Nodup from
    eq ▸ (show X.order.Nodup from (ordered X.G X.W).2.1))).2.2
  constructor
  · intro a; rw [lt,var_span,whole]
    constructor
    · exact fun h => ⟨cut.1 h,List.mem_toFinset.mp (m h)⟩
    rintro ⟨h,ha⟩
    exact (mem_union.mp (cut.2.1 h)).resolve_right fun h' => dis a ha a (List.mem_toFinset.mp h') rfl
  rw [var_span,whole]
  have no : e ∉ (var_pre X f b hd t e).1.toFinset := fun h => ne (List.mem_toFinset.mp (m h))
  have after : e ∈ (r.foldl (var_turn X f b hd t) (var_turn X f b hd t (var_pre X f b hd t e) e)).1.toFinset ↔
      e ∈ (var_turn X f b hd t (var_pre X f b hd t e) e).1.toFinset :=
    ⟨fun h => (mem_union.mp (var_post.2.1 h)).resolve_right (by simpa using nr), fun h => var_post.1 h⟩
  rw [after]
  unfold var_turn step var_Can
  dsimp only
  split
  · rename_i h; simp [h]
  · rename_i h; rw [iff_false_intro h]; exact iff_false_intro no


theorem var_actualRecord :
    GreedyRecord (var_span X f b hd t) id X.rank (var_faults X f b hd t) f k X.G X.W
      (fun a => (var_pre X f b hd t a).2) := by
  have adj (a) (h : a ∈ var_span X f b hd t) : Adj X.G (orientation a).1 (orientation a).2 := by
    have m := var_input X f b hd t h
    rw [← orient_eq a] at m
    exact ⟨X.simple _ _ m,m⟩
  refine ⟨?_,adj,?_⟩
  · intro a ha
    have yes := (var_viewAt X f b hd t (var_input X f b hd t ha)).2.mp ha
    unfold var_faults
    rw [dite_eq_left yes]
    exact yes.choose_spec
  intro e he a ha lt
  obtain ⟨_,_,_,_,past,le⟩ := X.splitAt (var_input X f b hd t he)
  have old := ((var_viewAt X f b hd t (var_input X f b hd t he)).1 a).mpr ⟨ha,lt⟩
  have inc := (var_sub X f b hd t (X.past e)).2 old
  refine ⟨⟨(adj a ha).1,?_⟩,?_⟩ <;> simp only [leftEnd,rightEnd,id_eq,orient_eq]
  · exact inc
  exact le a ((past a).mp lt)

theorem var_honest {C : Code V} (inc : C.1 ⊆ var_span X f b hd t)
    (ok : ∀ e F, (e,F) ∈ C.2 → e ∈ var_span X f b hd t ∧ F = var_faults X f b hd t e)
    (i : Fin k) : var_accurate X f k b (full hd t) (t i) C := by
  have recd := var_actualRecord X f b hd t
  intro e F mark
  obtain ⟨m,rfl⟩ := ok e F mark
  unfold var_demand var_before var_move
  rw [restore hd]
  refine ⟨var_input X f b hd t m,recd.witness e m,?_⟩
  intro a ha
  obtain ⟨mem,lt⟩ := mem_filter.mp ha
  have h := (recd.earlier e m a (inc mem) lt).1.2
  simp only [leftEnd,rightEnd,id_eq,orient_eq] at h
  exact h
end
end VFTEmulators.Length
