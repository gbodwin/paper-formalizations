import VFTEmulators.Metric
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod

namespace VFTEmulators
open Finset
open scoped ENNReal
noncomputable section
variable {V : Type*} {G H J : Graph V}
  {u v : V} {w : Weight V} {f t : ℕ}

def undirected (W : Sym2 V → ℝ≥0∞) : Weight V := fun x y => W s(x,y)

theorem reverse_cost {F : Finset V} {w : Weight V} (sym : ∀ x y, w x y = w y x)
    (G : Graph V) (u v : V) : dist G w F u v = dist G w F v u := by
  suffices aux : ∀ x y, dist G w F x y ≤ dist G w F y x from
    le_antisymm (aux u v) (aux v u)
  intro x y
  refine le_dist fun a p => ?_
  suffices h : Route G w F x y a from dist_le h
  induction p with
  | nil hx => exact .nil hx
  | @cons x y z a hx e p ih =>
    have q : Route G w F y x (w y x) := by
      simpa using Route.cons (w := w) p.start e.rev (.nil hx)
    rw [sym x y,add_comm]
    exact ih.join q

def forces (G H : Graph V) (w : Weight V) (f t : ℕ) (u v : V) (F : Finset V) :=
  F.card ≤ f ∧ u ∉ F ∧ v ∉ F ∧ t * w u v < cost G H w F u v

def covered (G H : Graph V) (w : Weight V) (f t : ℕ) (u v : V) :=
  ∀ F : Finset V, F.card ≤ f → u ∉ F → v ∉ F → cost G H w F u v ≤ t * w u v

theorem covered.mono (h : covered G H w f t u v) (inc : H ⊆ J) :
    covered G J w f t u v :=
  fun F hF hu hv => (antitone inc _ F u v).trans (h F hF hu hv)

theorem covered.rev (h : covered G H w f t u v) (sym : ∀ x y, w x y = w y x) :
    covered G H w f t v u := by
  intro F hF hv hu
  unfold cost
  rw [reverse_cost (reverse_cost sym G) H v u, sym v u]
  exact h F hF hu hv

def orientation (e : Sym2 V) : V × V :=
  Classical.choose (show ∃ p : V × V, s(p.1,p.2) = e from
    Sym2.ind (f := fun e => ∃ p : V × V, s(p.1,p.2) = e) (fun x y => ⟨(x,y), rfl⟩) e)

theorem orient_eq (e : Sym2 V) : s((orientation e).1,(orientation e).2) = e :=
  Classical.choose_spec (show ∃ p : V × V, s(p.1,p.2) = e from
    Sym2.ind (f := fun e => ∃ p : V × V, s(p.1,p.2) = e) (fun x y => ⟨(x,y), rfl⟩) e)

def schedule (G : Graph V) (W : Sym2 V → ℝ≥0∞) :=
  G.toList.mergeSort fun x y => decide (W x ≤ W y)

theorem ordered (G : Graph V) (W : Sym2 V → ℝ≥0∞) :
    (schedule G W).Pairwise (fun x y => W x ≤ W y) ∧ (schedule G W).Nodup ∧
    ∀ e, e ∈ schedule G W ↔ e ∈ G := by
  unfold schedule
  refine ⟨?_, (List.mergeSort_perm ..).nodup_iff.mpr G.nodup_toList,
    fun e => List.mem_mergeSort.trans mem_toList⟩
  exact (List.pairwise_mergeSort (le := fun x y => decide (W x ≤ W y))
    (fun _ _ _ h g => decide_eq_true (le_trans (of_decide_eq_true h) (of_decide_eq_true g)))
    (fun x y => by simp [le_total]) G.toList).imp (fun h => of_decide_eq_true h)

/-- Spanner edges in insertion order and the union of spanner and emulator edges. -/
abbrev State (V : Type*) := List (Sym2 V) × Graph V
abbrev Bonus (V : Type*) := List (Sym2 V) → V → V → Finset V → Graph V

variable [DecidableEq V]
open scoped Classical in
def step (G : Graph V) (w : Weight V) (f t : ℕ) (bonus : Bonus V)
    (s : State V) (e : Sym2 V) : State V :=
  let x := (orientation e).1
  let y := (orientation e).2
  if h : ∃ F, forces G s.2 w f t x y F then
    let history := s.1 ++ [e]
    (history, insert e s.2 ∪ bonus history x y h.choose)
  else s

variable {bonus : Bonus V} {a : State V} {e : Sym2 V}

theorem step_inc : a.2 ⊆ (step G w f t bonus a e).2 := by
  unfold step
  dsimp only
  split
  · exact (subset_insert ..).trans subset_union_left
  exact Subset.rfl

theorem step_cover (ht : 0 < t) (he : e ∈ G) (hne : (orientation e).1 ≠ (orientation e).2) :
    covered G (step G w f t bonus a e).2 w f t (orientation e).1 (orientation e).2 := by
  intro F hF hx hy
  unfold step
  dsimp only
  split
  · have hg : Adj G (orientation e).1 (orientation e).2 :=
      ⟨hne,by rw [orient_eq]; exact he⟩
    have h1 : (1 : ℝ≥0∞) ≤ t := by exact_mod_cast ht
    apply le_trans _ (show w _ _ ≤ (t : ℝ≥0∞) * w _ _ from le_mul_of_one_le_left zero_le h1)
    refine (edge _ hx hy ⟨hne,?_⟩).trans (edge w hx hy hg)
    rw [orient_eq]
    exact mem_union.mpr (.inl (mem_insert_self ..))
  · rename_i h
    exact le_of_not_gt (fun bad => h ⟨F,hF,hx,hy,bad⟩)

theorem run_inc (es : List (Sym2 V)) (a : State V) :
    a.2 ⊆ (es.foldl (step G w f t bonus) a).2 := by
  induction es generalizing a with
  | nil => exact Subset.rfl
  | cons e es ih => exact step_inc.trans (ih _)

theorem run_cover (ht : 0 < t) (he : e ∈ G) (hne : (orientation e).1 ≠ (orientation e).2)
    (es : List (Sym2 V)) (hm : e ∈ es) (a : State V) :
    covered G (es.foldl (step G w f t bonus) a).2 w f t (orientation e).1 (orientation e).2 := by
  induction es generalizing a with
  | nil => simp at hm
  | cons d es ih =>
    rcases List.mem_cons.mp hm with rfl | h
    · exact (step_cover ht he hne).mono (run_inc es _)
    exact ih h _

def greedy (G : Graph V) (W : Sym2 V → ℝ≥0∞) (f t : ℕ) (bonus : Bonus V) :=
  ((schedule G W).foldl (step G (undirected W) f t bonus) ([],∅)).2

theorem greedy_stretch (G : Graph V) (W : Sym2 V → ℝ≥0∞) (f : ℕ) (ht : 0 < t)
    (bonus : Bonus V) : Emulator G (greedy G W f t bonus) (undirected W) f t := by
  apply of_edges ht
  intro F hF x y hx hy h
  have eq := Sym2.eq_iff.mp (orient_eq s(x,y))
  have ne : (orientation s(x,y)).1 ≠ (orientation s(x,y)).2 := by
    rcases eq with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b]
    · exact h.1
    · exact Ne.symm h.1
  have c : covered G (greedy G W f t bonus) (undirected W) f t
      (orientation s(x,y)).1 (orientation s(x,y)).2 :=
    run_cover ht h.2 ne _ (((ordered G W).2.2 _).mpr h.2) _
  rcases eq with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b] at c
  · exact c F hF hx hy
  exact c.rev (fun i j => congrArg W Sym2.eq_swap) F hF hx hy

end
end VFTEmulators
