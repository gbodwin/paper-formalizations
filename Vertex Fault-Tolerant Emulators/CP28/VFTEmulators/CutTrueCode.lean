import VFTEmulators.CutCompression
namespace VFTEmulators.Length
open Live Finset
open scoped ENNReal Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {k d : ℕ}
  (X : Input V) (f b : ℕ) (hd : 0 < d) (t : Tape V d k) {e : Sym2 V}

def cut_turn := cut_step X f k (paths b k d (full hd t))
def cut_pre (e : Sym2 V) := cut_state X f b hd t (X.past e)
def cut_Can (e : Sym2 V) :=
  cutGate X (cut_pre X f b hd t e).2 f k e
def cut_faults (e : Sym2 V) := if h : ∃ F, cut_Can X f b hd t e F then h.choose else ∅

theorem cut_bounds (l : List (Sym2 V)) (u : State V) :
    u.1.toFinset ⊆ (l.foldl (cut_turn X f b hd t) u).1.toFinset ∧
    (l.foldl (cut_turn X f b hd t) u).1.toFinset ⊆ u.1.toFinset ∪ l.toFinset ∧
    (u.1.toFinset ⊆ u.2 → (l.foldl (cut_turn X f b hd t) u).1.toFinset ⊆ (l.foldl (cut_turn X f b hd t) u).2) := by
  induction l generalizing u with
  | nil => simp
  | cons e l ih =>
    rw [List.foldl_cons]
    obtain ⟨lo,hi,cut_sub⟩ := ih (cut_turn X f b hd t u e)
    refine ⟨Subset.trans ?_ lo,hi.trans ?_,fun h => cut_sub ?_⟩ <;>
      unfold cut_turn cut_step <;> dsimp only <;> split <;> (try simp) <;> grind

theorem cut_sub (l : List (Sym2 V)) :
    (cut_state X f b hd t l).1.toFinset ⊆ l.toFinset ∧ (cut_state X f b hd t l).1.toFinset ⊆ (cut_state X f b hd t l).2 := by
  obtain ⟨_,h,k⟩ := cut_bounds X f b hd t l ([],∅)
  exact ⟨by simpa [cut_state,cut_turn] using h,k (by simp)⟩

theorem cut_input (h : e ∈ cut_span X f b hd t) : e ∈ X.G :=
  ((ordered X.G X.W).2.2 e).mp (List.mem_toFinset.mp ((cut_sub X f b hd t _).1 h))

theorem cut_inj : Set.InjOn X.rank ↑(cut_span X f b hd t) :=
  fun _ ha _ _ eq => (List.idxOf_inj (((ordered X.G X.W).2.2 _).mpr (cut_input X f b hd t ha))).mp eq

theorem cut_viewAt (he : e ∈ X.G) :
    (∀ a, a ∈ (cut_pre X f b hd t e).1.toFinset ↔ a ∈ cut_span X f b hd t ∧ X.rank a < X.rank e) ∧
    (e ∈ cut_span X f b hd t ↔ ∃ F, cut_Can X f b hd t e F) := by
  obtain ⟨r,eq,ne,nr,lt,_⟩ := X.splitAt he
  have whole : cut_state X f b hd t X.order = r.foldl (cut_turn X f b hd t) (cut_turn X f b hd t (cut_pre X f b hd t e) e) := by
    rw [eq]; simp [cut_state,cut_turn,List.foldl_append,cut_pre]
  have m := (cut_sub X f b hd t (X.past e)).1
  change (cut_pre X f b hd t e).1.toFinset ⊆ _ at m
  have cut := cut_bounds X f b hd t (e :: r) (cut_pre X f b hd t e)
  have cut_post := cut_bounds X f b hd t r (cut_turn X f b hd t (cut_pre X f b hd t e) e)
  have dis := (List.nodup_append.mp (show (X.past e ++ e :: r).Nodup from
    eq ▸ (show X.order.Nodup from (ordered X.G X.W).2.1))).2.2
  constructor
  · intro a; rw [lt,cut_span,whole]
    constructor
    · exact fun h => ⟨cut.1 h,List.mem_toFinset.mp (m h)⟩
    rintro ⟨h,ha⟩
    exact (mem_union.mp (cut.2.1 h)).resolve_right fun h' => dis a ha a (List.mem_toFinset.mp h') rfl
  rw [cut_span,whole]
  have no : e ∉ (cut_pre X f b hd t e).1.toFinset := fun h => ne (List.mem_toFinset.mp (m h))
  have after : e ∈ (r.foldl (cut_turn X f b hd t) (cut_turn X f b hd t (cut_pre X f b hd t e) e)).1.toFinset ↔
      e ∈ (cut_turn X f b hd t (cut_pre X f b hd t e) e).1.toFinset :=
    ⟨fun h => (mem_union.mp (cut_post.2.1 h)).resolve_right (by simpa using nr), fun h => cut_post.1 h⟩
  rw [after]
  unfold cut_turn cut_step cut_Can
  dsimp only
  split
  · rename_i h; simp [h]
  · rename_i h; rw [iff_false_intro h]; exact iff_false_intro no


omit [DecidableEq V] [Fintype V] in
theorem detour {G A H J : Graph V} {F : Finset V} {x y : V}
    (sub : J ⊆ H) (cheap : J ⊆ A) :
    cost A H unitW F x y ≤ cost G J unitW F x y := by
  apply le_dist
  intro t path
  induction path with
  | nil h => exact (self _ _ h).le
  | @cons u v z t hu e q ih =>
    have low : 1 ≤ dist G unitW F u v := by
      apply le_dist
      intro _ r
      cases r with
      | nil => exact (e.1 rfl).elim
      | cons => exact le_add_right le_rfl
    exact (tri H _ F u v z).trans (add_le_add
      ((edge _ hu q.start (e.mono sub)).trans ((edge unitW hu q.start (e.mono cheap)).trans low)) ih)

theorem cut_witness (he : e ∈ cut_span X f b hd t) :
    cut_Can X f b hd t e (cut_faults X f b hd t e) := by
  have yes := (cut_viewAt X f b hd t (cut_input X f b hd t he)).2.mp he
  unfold cut_faults
  rw [dite_eq_left yes]
  exact yes.choose_spec

theorem cut_old (he : e ∈ X.G) :
    (cut_pre X f b hd t e).1.toFinset ⊆ light X e := by
  obtain ⟨_,_,_,_,past,le⟩ := X.splitAt he
  intro a ha
  have old := ((cut_viewAt X f b hd t he).1 a).mp ha
  exact mem_filter.mpr ⟨cut_input X f b hd t old.1,le _ ((past _).mp old.2)⟩

theorem cut_actualRecord :
    GreedyRecord (cut_span X f b hd t) id X.rank (cut_faults X f b hd t) f k X.G (fun _ => 1)
      (fun a => (cut_pre X f b hd t a).1.toFinset) := by
  have adj (a) (h : a ∈ cut_span X f b hd t) : Adj X.G (orientation a).1 (orientation a).2 := by
    have m := cut_input X f b hd t h
    rw [← orient_eq a] at m
    exact ⟨X.simple _ _ m,m⟩
  refine ⟨?_,adj,?_⟩
  · intro a ha
    obtain ⟨s,x,y,far⟩ := (cut_witness X f b hd t ha).2
    exact ⟨s,x,y,far.trans_le (detour (cut_sub X f b hd t (X.past a)).2
      (cut_old X f b hd t (cut_input X f b hd t ha)))⟩
  intro e he a ha lt
  have old := ((cut_viewAt X f b hd t (cut_input X f b hd t he)).1 a).mpr ⟨ha,lt⟩
  refine ⟨⟨(adj a ha).1,?_⟩,le_rfl⟩
  simpa only [leftEnd,rightEnd,id_eq,orient_eq] using old

theorem cut_honest {C : Code V} (inc : C.1 ⊆ cut_span X f b hd t)
    (ok : ∀ e F, (e,F) ∈ C.2 → e ∈ cut_span X f b hd t ∧ F = cut_faults X f b hd t e)
    (i : Fin k) : cut_accurate X f k b (full hd t) (t i) C := by
  have recd := cut_actualRecord X f b hd t
  intro e F mark
  obtain ⟨m,rfl⟩ := ok e F mark
  unfold cut_demand cut_before cut_move
  rw [restore hd]
  refine ⟨cut_input X f b hd t m,cut_witness X f b hd t m,?_⟩
  intro a ha
  obtain ⟨mem,lt⟩ := mem_filter.mp ha
  have h := (recd.earlier e m a (inc mem) lt).1.2
  simp only [leftEnd,rightEnd,id_eq,orient_eq] at h
  exact (cut_sub X f b hd t (X.past e)).2 h
end
end VFTEmulators.Length
