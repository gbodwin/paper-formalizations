import VFTEmulators.CutScreenBridge
namespace VFTEmulators.Inter
open Finset Live Length
open scoped Classical ENNReal
noncomputable section
variable {V B : Type} [DecidableEq V] [Fintype V] [DecidableEq B] {k d : ℕ}
  (X : Input V) (f b : ℕ) (hd : 0 < d) (t : Length.Tape V d k)
local notation "S" => cut_span X f b hd t


def cut_tests (C : Length.Code V) (i : Fin k) :=
  cut_offer X f k b (full hd t) (t i) (cut_screen X k C)

/-- Charge distinct parent supports of all cut_screened cut_trials of the required
size. The key includes the edge, so there is no multiplicity cost. -/
def cut_charges (D : View B S k) (C : Length.Code V) (e : Sym2 B) (i : Fin k) :=
  (((cut_tests X f b hd t C i).filter fun z => z.1 = projectEdge D.π e).image footprint).filter
    fun U => U.card = 2+i.val

variable {X f b hd t}
variable {D : View B (cut_span X f b hd t) k} {C : Length.Code V}
  {p l r : Word B} {u : ℕ} {a e : Sym2 B} {uv : V × V} {K : Word B → Prop}

omit [DecidableEq B] in
theorem cut_chargeBound (D : View B (cut_span X f b hd t) k) (C : Length.Code V) (i : Fin k) :
    ∑ e ∈ D.G, (cut_charges X f b hd t D C e i).card ≤ (cut_tests X f b hd t C i).card := by
  let M := cut_tests X f b hd t C i
  have le (e : Sym2 B) : (cut_charges X f b hd t D C e i).card ≤
      (M.filter fun z => z.1 = projectEdge D.π e).card :=
    (card_filter_le ..).trans card_image_le
  refine (sum_le_sum (fun e _ => le e)).trans ?_
  have h := sum_card_fiberwise_eq_card_filter M (D.G.image (projectEdge D.π)) Prod.fst
  rw [sum_image D.unique] at h
  exact h.le.trans (card_filter_le ..)

omit [DecidableEq B] in
theorem cut_offered {i : Fin k} {w : List.Vector V (i.val+2)} {e : Sym2 V}
    (ins : e ∈ S) (path : completed b k (cut_post X f b hd t e) e w.toList uv.1 uv.2)
    (test : cut_screen X k C e uv.1 uv.2 ∧ uv.1 ≠ uv.2) :
    (e,w) ∈ cut_tests X f b hd t C i := by
  have m := Length.cut_input X f b hd t ins
  have yes := (cut_viewAt X f b hd t m).2.mp ins
  simp only [cut_tests,cut_offer,mem_filter,mem_univ,true_and,cut_demand,Length.cut_before,cut_move,restore hd]
  exact ⟨m,yes,uv.1,uv.2,test.2,path,test.1⟩

theorem cut_charged (real : cut_Realizes X f b hd t D) (inc : C.1 ⊆ S)
    (g : Seg D K u p) (ep : endsAt D.G D.π p uv) (top : Top D p e)
    (cap : Captured D C e uv) :
    ∃ i, support D.π p ∈ cut_charges X f b hd t D C e i := by
  have z := cut_sees real inc cap
  have m := D.inc _ ((info D g).2.2.1 e top.1)
  obtain ⟨l,sz,eq,path⟩ := cut_completedWord real g ep top
  have ne : p ≠ [] := by intro h;have := top.1;simp [h] at this
  have pos := List.length_pos_of_ne_nil ne
  have len := (info D g).1
  let i : Fin k := ⟨p.length-1,by omega⟩
  let w : List.Vector V (i.val+2) := ⟨l,by dsimp [i];omega⟩
  have h : (projectEdge D.π e,w) ∈ cut_tests X f b hd t C i := cut_offered (uv := uv) m path z
  refine ⟨i,mem_filter.mpr ⟨mem_image.mpr ⟨(_,w),mem_filter.mpr ⟨h,rfl⟩,?_⟩,?_⟩⟩
  · change support id (chainEdges l) = _
    rw [eq,supportMap]
  obtain ⟨x,y,T,_⟩ := ep
  rw [nodes D g ne T (cut_liftRecord real)]
  dsimp [i];omega

theorem cut_noLater (real : cut_Realizes X f b hd t D) (inc : C.1 ⊆ S) {R L : ℕ}
    (pick : ∀ a ∈ D.G, ∀ uv u T, Later D f R L a uv u T → Captured D C a uv) :
    Barrier D (Record.clearOf D.π (cut_charges X f b hd t D C)) f R L := by
  intro u p g _ uv ep e top v T later
  have yes := pick e ((info D g).2.2.1 e top.1) uv v T later
  obtain ⟨i,m⟩ := cut_charged real inc g ep top yes
  obtain ⟨l,r,_,_,ok⟩ := g
  exact ok p ⟨l,r,rfl⟩ e top.1 i m
end
end VFTEmulators.Inter
