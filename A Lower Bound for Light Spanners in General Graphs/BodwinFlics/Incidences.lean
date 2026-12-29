import BodwinFlics.Projection
import BodwinFlics.IncidenceSampling
import Mathlib.Algebra.BigOperators.Fin

/-! §2.3. Both incidences at each join index distinct coordinates of
the global product of independent samples. -/
namespace BodwinFlics
open SimpleGraph
variable {I : Type*} {B : ℕ}

def entries (l : List (I × I)) : List I := l.flatMap (fun p => [p.1,p.2])

theorem entries_cons (x y : I) (l : List (I × I)) :
    entries ((x,y)::l) = x :: y :: entries l := rfl

def coord (l : List (I × I)) (t : Fin l.length × Bool) : I :=
  if t.2 then (l.get t.1).2 else (l.get t.1).1

theorem coord_mem (l : List (I × I)) (t : Fin l.length × Bool) :
    coord l t ∈ entries l := by
  apply List.mem_flatMap.mpr
  refine ⟨l.get t.1,List.get_mem _ _,?_⟩
  unfold coord
  split <;> simp

theorem coord_injective (l : List (I × I)) (h : (entries l).Nodup) :
    Function.Injective (coord l) := by
  induction l with
  | nil =>
    rintro ⟨i,_⟩
    exact Fin.elim0 i
  | cons t l ih =>
    obtain ⟨x,y⟩ := t
    simp only [entries_cons, List.nodup_cons,List.mem_cons,not_or] at h
    obtain ⟨⟨hne,hx⟩,hy,hd⟩ := h
    rintro ⟨i,c⟩ ⟨j,d⟩ he
    cases i using Fin.cases <;> cases j using Fin.cases
    · cases c <;> cases d <;> simp [coord,hne,Ne.symm hne] at he ⊢
    · rename_i j
      have hj : coord l (j,d) ∈ entries l := coord_mem _ _
      cases c
      · have he' : x = coord l (j,d) := he
        exact (hx (he'.symm ▸ hj)).elim
      · have he' : y = coord l (j,d) := he
        exact (hy (he'.symm ▸ hj)).elim
    · rename_i i
      have hi : coord l (i,c) ∈ entries l := coord_mem _ _
      cases d
      · have he' : coord l (i,c) = x := he
        exact (hx (he' ▸ hi)).elim
      · have he' : coord l (i,c) = y := he
        exact (hy (he' ▸ hi)).elim
    · rename_i i j
      have he' : coord l (i,c) = coord l (j,d) := he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ih hd he')
      rfl

theorem entries_sum (ω : I → Fin B) (l : List (I × I)) :
    (∑ i : Fin l.length, gap (ω (coord l (i,false)),ω (coord l (i,true)))) =
      (l.map (fun t => gap (ω t.1,ω t.2))).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    change (∑ i : Fin (l.length+1), gap (ω (coord (x::l) (i,false)),
      ω (coord (x::l) (i,true)))) = _
    rw [Fin.sum_univ_succ, List.map_cons,List.sum_cons]
    exact congrArg (gap (ω x.1,ω x.2) + ·) ih

variable {V : Type*} {G : SimpleGraph V} {u v : V}

def bothWays {u v : V} (p : G.Walk u v) : List (V × V) :=
  match p with
  | .nil => []
  | @Walk.cons _ _ x y _ _ q => (x,y) :: (y,x) :: bothWays q

theorem bothWays_edge (p : G.Walk u v) {x y : V}
    (he : (x,y) ∈ bothWays p) : s(x,y) ∈ p.edges := by
  induction p with
  | nil => simp [bothWays] at he
  | @cons a b z h q ih =>
    simp only [bothWays,List.mem_cons,Prod.mk.injEq] at he
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|hh
    · simp
    · rw [Sym2.eq_swap]; simp
    · exact List.mem_cons_of_mem _ (ih hh)

theorem bothWays_nodup (p : G.Walk u v) (hp : p.IsTrail) : (bothWays p).Nodup := by
  induction p with
  | nil => simp [bothWays]
  | @cons a b z h q ih =>
    obtain ⟨hn,hq⟩ := List.nodup_cons.mp hp.edges_nodup
    simp only [bothWays,List.nodup_cons,List.mem_cons,not_or]
    refine ⟨⟨fun he => h.ne (Prod.mk.inj he).1,fun he => hn (bothWays_edge _ he)⟩,
      fun he => hn ?_,ih ⟨hq⟩⟩
    change s(a,b) ∈ q.edges
    rw [Sym2.eq_swap]
    exact bothWays_edge _ he

theorem entries_joins (p : G.Walk u v) (a b : V) :
    entries (joins p a b) = (u,a) :: (bothWays p ++ [(v,b)]) := by
  induction p generalizing a with
  | nil => rfl
  | cons _ _ ih => rw [joins,entries_cons,ih,bothWays]; rfl

theorem joins_nodup (e : G.Adj u v) (p : G.Walk v u) (hp : (Walk.cons e p).IsTrail) :
    (entries (joins p u v)).Nodup := by
  have hn := bothWays_nodup _ hp
  rw [bothWays] at hn
  rw [entries_joins, ← List.cons_append, List.nodup_append_comm]
  exact hn

theorem cycle_incidence {L : ℕ} (e : G.Adj u v) (p : G.Walk v u)
    (hp : (Walk.cons e p).IsTrail) (hl : p.length+1 = L) :
    ∃ j : Fin L × Bool ↪ V × V, ∀ ω : V × V → Fin B,
      stepCount (observe j ω) = steps ω p u v := by
  have hn := joins_nodup e p hp
  have hh : (joins p u v).length = L := (joins_length p u v).trans hl
  clear hl
  subst L
  exact ⟨⟨_,coord_injective _ hn⟩,fun ω => entries_sum ω _⟩

end BodwinFlics
