import VFTEmulators.VarScreenBridge
namespace VFTEmulators.Inter
open Finset Live Length
open scoped Classical ENNReal
noncomputable section
variable {V B : Type} [DecidableEq V] [Fintype V] [protocol : PathRule V] [DecidableEq B] {k d : ℕ}
  (X : Input V) (f b : ℕ) (hd : 0 < d) (t : Length.Tape V d k)
local notation "S" => var_span X f b hd t


def var_tests (C : Length.Code V) (i : Fin k) :=
  var_offer X f k b (full hd t) (t i) (screen X k C)



/-- Charge distinct parent supports of all var_screened var_trials of the required
size. The key includes the edge, so there is no multiplicity cost. -/
def var_charges (D : View B S k) (C : Length.Code V) (e : Sym2 B) (i : Fin k) :=
  (((var_tests X f b hd t C i).filter fun z => z.1 = projectEdge D.π e).image footprint).filter
    fun U => U.card = 2+i.val

variable {X f b hd t}
variable {D : View B (var_span X f b hd t) k} {C : Length.Code V}
  {p l r : Word B} {u : ℕ} {a e : Sym2 B} {uv : V × V} {K : Word B → Prop}

omit [DecidableEq B] in
theorem var_chargeBound (D : View B (var_span X f b hd t) k) (C : Length.Code V) (i : Fin k) :
    ∑ e ∈ D.G, (var_charges X f b hd t D C e i).card ≤ (var_tests X f b hd t C i).card := by
  let M := var_tests X f b hd t C i
  have le (e : Sym2 B) : (var_charges X f b hd t D C e i).card ≤
      (M.filter fun z => z.1 = projectEdge D.π e).card :=
    (card_filter_le ..).trans card_image_le
  refine (sum_le_sum (fun e _ => le e)).trans ?_
  have h := sum_card_fiberwise_eq_card_filter M (D.G.image (projectEdge D.π)) Prod.fst
  rw [sum_image D.unique] at h
  exact h.le.trans (card_filter_le ..)

omit [DecidableEq B] in
theorem var_offered {i : Fin k} {w : List.Vector V (i.val+2)} {e : Sym2 V}
    (ins : e ∈ S) (path : completed b k (var_post X f b hd t e) e w.toList uv.1 uv.2)
    (sel : protocol.accepts w.toList uv.1 uv.2)
    (test : screen X k C e uv.1 uv.2 ∧ uv.1 ≠ uv.2) :
    (e,w) ∈ var_tests X f b hd t C i := by
  have m := Length.var_input X f b hd t ins
  have yes := (var_viewAt X f b hd t m).2.mp ins
  simp only [var_tests,var_offer,mem_filter,mem_univ,true_and,var_demand,Length.var_before,var_move,restore hd]
  exact ⟨m,yes,uv.1,uv.2,test.2,path,sel,test.1⟩

theorem var_charged (real : var_Realizes X f b hd t D) (inc : C.1 ⊆ S)
    (g : Seg D K u p) (ep : endsAt D.G D.π p uv) (top : Top D p e)
    (cap : Captured D C e uv) :
    ∃ i, support D.π p ∈ var_charges X f b hd t D C e i := by
  have z := var_sees real inc cap
  have m := D.inc _ ((info D g).2.2.1 e top.1)
  obtain ⟨l,sz,eq,path⟩ := var_completedWord real g ep top
  have ne : p ≠ [] := by intro h;have := top.1;simp [h] at this
  have pos := List.length_pos_of_ne_nil ne
  have len := (info D g).1
  let i : Fin k := ⟨p.length-1,by omega⟩
  have card : (support D.π p).card = p.length+1 := by
    obtain ⟨x,y,T,_⟩ := ep
    exact nodes D g ne T (var_liftRecord real)
  have foot : support id (chainEdges l) = support D.π p := by rw [eq,supportMap]
  have nd : l.Nodup := by
    have le := card_le_card (Aggregate.insideList l)
    rw [foot,card,← sz] at le
    exact (Multiset.toFinset_card_eq_card_iff_nodup (m := (l : Multiset V))).mp
      (le_antisymm (List.toFinset_card_le _) le)
  have pay (q : List V) (a : V × V) (sz' : q.length = p.length+1)
      (fit : support id (chainEdges q) = support D.π p)
      (route : completed b k (var_post X f b hd t (projectEdge D.π e)) (projectEdge D.π e) q a.1 a.2)
      (sel : protocol.accepts q a.1 a.2)
      (test : screen X k C (projectEdge D.π e) a.1 a.2 ∧ a.1 ≠ a.2) :
      support D.π p ∈ var_charges X f b hd t D C e i := by
    let w : List.Vector V (i.val+2) := ⟨q,by dsimp [i];omega⟩
    have h : (projectEdge D.π e,w) ∈ var_tests X f b hd t C i :=
      var_offered (uv:=a) m route sel test
    exact mem_filter.mpr ⟨mem_image.mpr ⟨(_,w),mem_filter.mpr ⟨h,rfl⟩,fit⟩,by dsimp [i];omega⟩
  refine ⟨i,?_⟩
  rcases protocol.covers l _ _ z.2 nd with yes|yes
  · exact pay l uv sz foot path yes z
  refine pay l.reverse (uv.2,uv.1) (by rw [List.length_reverse,sz]) ?_ (flip_path path) yes ?_
  · rw [chain_flip,support,List.toFinset_reverse]
    exact foot
  refine ⟨?_,Ne.symm z.2⟩
  obtain ⟨a,F,m',old,use⟩ := z.1
  refine ⟨a,F,m',old,useful_iff.mpr ⟨Ne.symm z.2,?_⟩⟩
  have u := (useful_iff.mp use).2
  dsimp only at u ⊢
  rw [show s(uv.2,uv.1) = s(uv.1,uv.2) from Sym2.eq_swap]
  exact u

theorem var_noLater (real : var_Realizes X f b hd t D) (inc : C.1 ⊆ S) {R L : ℕ}
    (pick : ∀ a ∈ D.G, ∀ uv u T, Later D f R L a uv u T → Captured D C a uv) :
    Barrier D (Record.clearOf D.π (var_charges X f b hd t D C)) f R L := by
  intro u p g _ uv ep e top v T later
  have yes := pick e ((info D g).2.2.1 e top.1) uv v T later
  obtain ⟨i,m⟩ := var_charged real inc g ep top yes
  obtain ⟨l,r,_,_,ok⟩ := g
  exact ok p ⟨l,r,rfl⟩ e top.1 i m
end
end VFTEmulators.Inter
