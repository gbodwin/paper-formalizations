import VFTEmulators.CheckpointTwentyFive
namespace VFTEmulators.Policy
open Finset
open scoped Classical ENNReal
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {d f : ℕ}
abbrev Key := Live.Key
abbrev Coins := Live.Coins

/-- A deterministic rule sees the graph, previous spanner list and mixed graph.
The rule never receives the current or future random tape. -/
structure Input (V : Type) extends Live.Input V where
  rule : ℕ → State V → Sym2 V → Finset V → Prop
  protect : ℕ → ℕ
  accept : ∀ f s e F, e ∈ G → rule f s e F →
    forces (G.filter (fun a => W a ≤ W e)) s.2 unitW f 5 (orientation e).1 (orientation e).2 F
  skip : ∀ f s e, e ∈ G → (¬ ∃ F, rule f s e F) →
    covered G s.2 (undirected W) (protect f) 5 (orientation e).1 (orientation e).2

namespace Input
variable (X : Input V) (f : ℕ) (c : Coins V d)
  {a e : Sym2 V} {p : V × V}

def step (bonus : Bonus V) (s : State V) (e : Sym2 V) : State V :=
  let x := (orientation e).1
  let y := (orientation e).2
  if h : ∃ F, X.rule f s e F then
    let history := s.1 ++ [e]
    (history, insert e s.2 ∪ bonus history x y h.choose)
  else s

theorem run_inc {bonus : Bonus V} (es : List (Sym2 V)) (a : State V) :
    a.2 ⊆ (es.foldl (X.step f bonus) a).2 := by
  induction es generalizing a with
  | nil => exact Subset.rfl
  | cons e es ih =>
    apply Subset.trans _ (ih _)
    unfold step
    dsimp only
    split
    · exact (subset_insert ..).trans subset_union_left
    exact Subset.rfl

def order := schedule X.G X.W
def rank (e : Sym2 V) := X.order.idxOf e
def toss (c : Coins V d) (e : Sym2 V) (x y : V) := c (e,x,y)
def next (c : Coins V d) :=
  X.step f (pairs d (toss c))
def state (l : List (Sym2 V)) := l.foldl (X.next f c) ([],∅)
def past (e : Sym2 V) := X.order.take (X.rank e)
def pre (e : Sym2 V) := X.state f c (X.past e)
def result := (X.state f c X.order).2
def S := (X.state f c X.order).1.toFinset
def Can (e : Sym2 V) :=
  X.rule f (X.pre f c e) e
def fault (e : Sym2 V) := if h : ∃ F, X.Can f c e F then h.choose else ∅
def trials := univ.filter fun k : Key V =>
  k.1 ∈ X.S f c ∧ k.2 ∈ middles (X.S f c) X.rank (X.fault f c) k.1

theorem bounds (l : List (Sym2 V)) (b : State V) :
    b.1.toFinset ⊆ (l.foldl (X.next f c) b).1.toFinset ∧
    (l.foldl (X.next f c) b).1.toFinset ⊆ b.1.toFinset ∪ l.toFinset ∧
    (b.1.toFinset ⊆ b.2 → (l.foldl (X.next f c) b).1.toFinset ⊆ (l.foldl (X.next f c) b).2) := by
  induction l generalizing b with
  | nil => simp
  | cons e l ih =>
    rw [List.foldl_cons]
    obtain ⟨lo,hi,sub⟩ := ih (X.next f c b e)
    refine ⟨Subset.trans ?_ lo,hi.trans ?_,fun h => sub ?_⟩ <;>
      unfold next step <;> dsimp only <;> split <;> (try simp) <;> grind

theorem sub (l : List (Sym2 V)) :
    (X.state f c l).1.toFinset ⊆ l.toFinset ∧ (X.state f c l).1.toFinset ⊆ (X.state f c l).2 := by
  obtain ⟨_,h,k⟩ := X.bounds f c l ([],∅)
  exact ⟨by simpa [state] using h,k (by simp)⟩

theorem input (h : e ∈ X.S f c) : e ∈ X.G :=
  ((ordered X.G X.W).2.2 e).mp (List.mem_toFinset.mp ((X.sub f c _).1 h))

theorem inj : Set.InjOn X.rank ↑(X.S f c) :=
  fun _ ha _ _ eq => (List.idxOf_inj (((ordered X.G X.W).2.2 _).mpr (X.input f c ha))).mp eq

omit [Fintype V] in
theorem splitAt (he : e ∈ X.G) :
    ∃ r, X.order = X.past e ++ e :: r ∧ e ∉ X.past e ∧ e ∉ r ∧
      (∀ a, X.rank a < X.rank e ↔ a ∈ X.past e) ∧
      (∀ a ∈ X.past e, X.W a ≤ X.W e) := by
  obtain ⟨l,r,eq⟩ := List.mem_iff_append.mp (((ordered X.G X.W).2.2 e).mpr he)
  change X.order = _ at eq
  have nd : (l ++ e :: r).Nodup := eq ▸ (show X.order.Nodup from (ordered X.G X.W).2.1)
  have ne : e ∉ l := fun h => (List.nodup_append.mp nd).2.2 e h _ (by simp) rfl
  have old : X.past e = l := by
    simp [past,rank,eq,List.idxOf_append_of_notMem ne]
  rw [old]
  refine ⟨r,eq,ne,(List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1,?_,?_⟩
  · intro a; rw [rank,rank,eq]; exact idx_prefix _ _ _ _ nd
  have sorted : X.order.Pairwise (fun i j => X.W i ≤ X.W j) := (ordered X.G X.W).1
  rw [eq] at sorted
  exact fun a ha => (List.pairwise_append.mp sorted).2.2 a ha e (by simp)

theorem viewAt (he : e ∈ X.G) :
    (∀ a, a ∈ (X.pre f c e).1.toFinset ↔ a ∈ X.S f c ∧ X.rank a < X.rank e) ∧
    (e ∈ X.S f c ↔ ∃ F, X.Can f c e F) := by
  obtain ⟨r,eq,ne,nr,lt,_⟩ := X.splitAt he
  have whole : X.state f c X.order = r.foldl (X.next f c) (X.next f c (X.pre f c e) e) := by
    rw [eq]; simp [state,List.foldl_append,pre]
  have m := (X.sub f c (X.past e)).1
  change (X.pre f c e).1.toFinset ⊆ _ at m
  have cut := X.bounds f c (e :: r) (X.pre f c e)
  have post := X.bounds f c r (X.next f c (X.pre f c e) e)
  have dis := (List.nodup_append.mp (show (X.past e ++ e :: r).Nodup from
    eq ▸ (show X.order.Nodup from (ordered X.G X.W).2.1))).2.2
  constructor
  · intro a; rw [lt,S,whole]
    constructor
    · exact fun h => ⟨cut.1 h,List.mem_toFinset.mp (m h)⟩
    rintro ⟨h,ha⟩
    exact (mem_union.mp (cut.2.1 h)).resolve_right fun h' => dis a ha a (List.mem_toFinset.mp h') rfl
  rw [S,whole]
  have no : e ∉ (X.pre f c e).1.toFinset := fun h => ne (List.mem_toFinset.mp (m h))
  have after : e ∈ (r.foldl (X.next f c) (X.next f c (X.pre f c e) e)).1.toFinset ↔
      e ∈ (X.next f c (X.pre f c e) e).1.toFinset :=
    ⟨fun h => (mem_union.mp (post.2.1 h)).resolve_right (by simpa using nr), fun h => post.1 h⟩
  rw [after]
  unfold next step Can
  dsimp only
  split
  · rename_i h; simp [h]
  · rename_i h; rw [iff_false_intro h]; exact iff_false_intro no

end Input
end
end VFTEmulators.Policy
