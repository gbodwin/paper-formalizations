import OnlineReachabilityPreservers.TurnSpacing

/-! Greedily choose labels at each vertex. Every two chosen labels have
a competing direct label strictly after the earlier one. An unchosen
label has all its competing direct labels at or before its last cut. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.WindowPair.Turn
open Finset Comparison Detour TerminalCut
open scoped Classical
variable {n p t : ℕ} {rows : Family n p}

def Apart (E : Fin p → Fin p → Prop) (s : Finset (Fin p)) :=
  ∀ ⦃i j⦄, i ∈ s → j ∈ s → j < i → ∃ R, j < R ∧ E i R

def Hits (E : Fin p → Fin p → Prop) (s u : Finset (Fin p)) :=
  ∀ i ∈ s, i ∉ u → ∃ j ∈ u, j < i ∧ ∀ R, E i R → R ≤ j

theorem greedy (E : Fin p → Fin p → Prop) (s : Finset (Fin p)) :
    ∃ u ⊆ s, Apart E u ∧ Hits E s u := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases ne : s.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp ne]
      exact ⟨∅,Subset.rfl,fun _ _ m => (notMem_empty _ m).elim,fun _ m => (notMem_empty _ m).elim⟩
    let a := s.min' ne
    have ma : a ∈ s := min'_mem _ _
    let v := s.filter fun i => a < i ∧ ∃ R, a < R ∧ E i R
    have small : v ⊂ s :=
      ⟨filter_subset ..,fun bad => (lt_irrefl a) (mem_filter.mp (bad ma)).2.1⟩
    obtain ⟨u,sub,sep,hit⟩ := ih v small
    refine ⟨insert a u,insert_subset ma (sub.trans small.1),?_,?_⟩
    · intro i j mi mj lt
      rcases mem_insert.mp mi with e|hi
      · subst i
        exact (lt.not_ge (min'_le _ j ((insert_subset ma (sub.trans small.1)) mj))).elim
      rcases mem_insert.mp mj with rfl|hj
      · exact (mem_filter.mp (sub hi)).2.2
      exact sep hi hj lt
    intro i mi off
    by_cases m : i ∈ v
    · obtain ⟨j,hj,lt,b⟩ := hit i m (fun hu => off (mem_insert_of_mem hu))
      exact ⟨j,mem_insert_of_mem hj,lt,b⟩
    have strict : a < i := lt_of_le_of_ne (min'_le _ _ mi) (fun eq =>
      off (eq ▸ mem_insert_self a u))
    exact ⟨a,mem_insert_self a u,strict,fun R e => le_of_not_gt fun lt =>
      m (mem_filter.mpr ⟨mi,strict,R,lt,e⟩)⟩

theorem past (s : Finset (Fin p)) (v : Fin n) (i : Fin p)
    (late : ∀ j ∈ s, j < i → ∃ R, j < R ∧ Possible rows t v i R) :
    rank s i ≤ score s rows v t i := by
  apply le_min le_rfl
  by_cases ne : (predecessors s i).Nonempty
  case neg => simp [rank,not_nonempty_iff_eq_empty.mp ne]
  let j := (predecessors s i).max' ne
  have mj : j ∈ predecessors s i := max'_mem _ _
  obtain ⟨R,gt,ok⟩ := late j (mem_filter.mp mj).1 (mem_filter.mp mj).2
  refine le_trans ?_ (le_sup (f:=rank s) (mem_filter.mpr ⟨mem_univ R,ok⟩))
  apply card_le_card
  intro k hk
  exact mem_filter.mpr ⟨(mem_filter.mp hk).1,lt_of_le_of_lt (le_max' _ _ hk) gt⟩

theorem pivot (rows pool : Family n p) (t : ℕ) :
    ∃ picked : Family n p, (∀ i, (picked i).Sublist (pool i)) ∧
      Recent rows picked t 0 ∧ ∀ v, Hits (Possible rows t v) (active pool v) (active picked v) := by
  choose u sub sep hit using fun v => greedy (Possible rows t v) (active pool v)
  let picked (i : Fin p) := (pool i).filter fun v => decide (i ∈ u v)
  have eq (v : Fin n) : active picked v = u v := by
    ext i
    simp only [active,mem_filter,mem_univ,true_and,picked,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun hi => ⟨(mem_filter.mp (sub v hi)).2,hi⟩⟩
  refine ⟨picked,fun i => List.filter_sublist,?_,?_⟩
  · intro i v hv
    rw [eq,Nat.add_zero]
    exact past _ _ _ fun j hj lt => sep v (of_decide_eq_true (List.mem_filter.mp hv).2) hj lt
  intro v
  rw [eq]
  exact hit v

end OnlineReachabilityPreservers.WindowPair.Turn
