import VFTEmulators.Compression
namespace VFTEmulators.Length
open Live Finset
open scoped ENNReal Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {k d : ℕ}
  (X : Input V) (f b : ℕ) (hd : 0 < d) (t : Tape V d k) {e : Sym2 V}

def turn := step X.G (undirected X.W) f (2*k-1) (paths b k d (full hd t))
def pre (e : Sym2 V) := state X f b hd t (X.past e)
def Can (e : Sym2 V) :=
  forces X.G (pre X f b hd t e).2 (undirected X.W) f (2*k-1) (orientation e).1 (orientation e).2
def faults (e : Sym2 V) := if h : ∃ F, Can X f b hd t e F then h.choose else ∅

theorem bounds (l : List (Sym2 V)) (u : State V) :
    u.1.toFinset ⊆ (l.foldl (turn X f b hd t) u).1.toFinset ∧
    (l.foldl (turn X f b hd t) u).1.toFinset ⊆ u.1.toFinset ∪ l.toFinset ∧
    (u.1.toFinset ⊆ u.2 → (l.foldl (turn X f b hd t) u).1.toFinset ⊆ (l.foldl (turn X f b hd t) u).2) := by
  induction l generalizing u with
  | nil => simp
  | cons e l ih =>
    rw [List.foldl_cons]
    obtain ⟨lo,hi,sub⟩ := ih (turn X f b hd t u e)
    refine ⟨Subset.trans ?_ lo,hi.trans ?_,fun h => sub ?_⟩ <;>
      unfold turn step <;> dsimp only <;> split <;> (try simp) <;> grind

theorem sub (l : List (Sym2 V)) :
    (state X f b hd t l).1.toFinset ⊆ l.toFinset ∧ (state X f b hd t l).1.toFinset ⊆ (state X f b hd t l).2 := by
  obtain ⟨_,h,k⟩ := bounds X f b hd t l ([],∅)
  exact ⟨by simpa [state,turn] using h,k (by simp)⟩

theorem input (h : e ∈ span X f b hd t) : e ∈ X.G :=
  ((ordered X.G X.W).2.2 e).mp (List.mem_toFinset.mp ((sub X f b hd t _).1 h))

theorem inj : Set.InjOn X.rank ↑(span X f b hd t) :=
  fun _ ha _ _ eq => (List.idxOf_inj (((ordered X.G X.W).2.2 _).mpr (input X f b hd t ha))).mp eq

theorem viewAt (he : e ∈ X.G) :
    (∀ a, a ∈ (pre X f b hd t e).1.toFinset ↔ a ∈ span X f b hd t ∧ X.rank a < X.rank e) ∧
    (e ∈ span X f b hd t ↔ ∃ F, Can X f b hd t e F) := by
  obtain ⟨r,eq,ne,nr,lt,_⟩ := X.splitAt he
  have whole : state X f b hd t X.order = r.foldl (turn X f b hd t) (turn X f b hd t (pre X f b hd t e) e) := by
    rw [eq]; simp [state,turn,List.foldl_append,pre]
  have m := (sub X f b hd t (X.past e)).1
  change (pre X f b hd t e).1.toFinset ⊆ _ at m
  have cut := bounds X f b hd t (e :: r) (pre X f b hd t e)
  have post := bounds X f b hd t r (turn X f b hd t (pre X f b hd t e) e)
  have dis := (List.nodup_append.mp (show (X.past e ++ e :: r).Nodup from
    eq ▸ (show X.order.Nodup from (ordered X.G X.W).2.1))).2.2
  constructor
  · intro a; rw [lt,span,whole]
    constructor
    · exact fun h => ⟨cut.1 h,List.mem_toFinset.mp (m h)⟩
    rintro ⟨h,ha⟩
    exact (mem_union.mp (cut.2.1 h)).resolve_right fun h' => dis a ha a (List.mem_toFinset.mp h') rfl
  rw [span,whole]
  have no : e ∉ (pre X f b hd t e).1.toFinset := fun h => ne (List.mem_toFinset.mp (m h))
  have after : e ∈ (r.foldl (turn X f b hd t) (turn X f b hd t (pre X f b hd t e) e)).1.toFinset ↔
      e ∈ (turn X f b hd t (pre X f b hd t e) e).1.toFinset :=
    ⟨fun h => (mem_union.mp (post.2.1 h)).resolve_right (by simpa using nr), fun h => post.1 h⟩
  rw [after]
  unfold turn step Can
  dsimp only
  split
  · rename_i h; simp [h]
  · rename_i h; rw [iff_false_intro h]; exact iff_false_intro no


theorem actualRecord :
    GreedyRecord (span X f b hd t) id X.rank (faults X f b hd t) f k X.G X.W
      (fun a => (pre X f b hd t a).2) := by
  have adj (a) (h : a ∈ span X f b hd t) : Adj X.G (orientation a).1 (orientation a).2 := by
    have m := input X f b hd t h
    rw [← orient_eq a] at m
    exact ⟨X.simple _ _ m,m⟩
  refine ⟨?_,adj,?_⟩
  · intro a ha
    have yes := (viewAt X f b hd t (input X f b hd t ha)).2.mp ha
    unfold faults
    rw [dite_eq_left yes]
    exact yes.choose_spec
  intro e he a ha lt
  obtain ⟨_,_,_,_,past,le⟩ := X.splitAt (input X f b hd t he)
  have old := ((viewAt X f b hd t (input X f b hd t he)).1 a).mpr ⟨ha,lt⟩
  have inc := (sub X f b hd t (X.past e)).2 old
  refine ⟨⟨(adj a ha).1,?_⟩,?_⟩ <;> simp only [leftEnd,rightEnd,id_eq,orient_eq]
  · exact inc
  exact le a ((past a).mp lt)

theorem honest {C : Code V} (inc : C.1 ⊆ span X f b hd t)
    (ok : ∀ e F, (e,F) ∈ C.2 → e ∈ span X f b hd t ∧ F = faults X f b hd t e)
    (i : Fin k) : accurate X f k b (full hd t) (t i) C := by
  have recd := actualRecord X f b hd t
  intro e F mark
  obtain ⟨m,rfl⟩ := ok e F mark
  unfold demand before move
  rw [restore hd]
  refine ⟨input X f b hd t m,recd.witness e m,?_⟩
  intro a ha
  obtain ⟨mem,lt⟩ := mem_filter.mp ha
  have h := (recd.earlier e m a (inc mem) lt).1.2
  simp only [leftEnd,rightEnd,id_eq,orient_eq] at h
  exact h
end
end VFTEmulators.Length
