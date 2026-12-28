import RestorableShortestPaths.CoreBFS

/-!
# One source search and its work

This is a RAM work count. Each layer costs one step of overhead, one
visit per frontier vertex, and two visits per offered edge (generation
and relaxation). Each visit uses a bounded number of vertex-indexed
loads/stores, list operations and exact weight operations. The predecessor
pointers share storage. The reversed list of layers lets a later pair
query propagate its own marks without rerunning the graph search.
-/

namespace RestorableShortestPaths.BFS

universe u

structure History (V : Type u) where
  final : State V
  levels : List (List V)
  work : Nat

variable {V : Type u} [DecidableEq V] {G : Graph V} {w : Arc V → Int} {π : Scheme V}
  {net : Network V} {s t x y : V} {st : State V} {n : Nat}

def track (net : Network V) (s : V) : Nat → History V
  | 0 => ⟨initial s,[[s]],1⟩
  | k+1 =>
    let r := track net s k
    let A := expand net r.final
    let st := load r.final.table A
    ⟨st,st.frontier :: r.levels,r.work + 1 + r.final.frontier.length + 2*A.length⟩

theorem track_final (net : Network V) (s : V) (k : Nat) :
    (track net s k).final = run net s k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [track,ih,run,step]

theorem track_levels (net : Network V) (s : V) (k : Nat) :
    (track net s (k+1)).levels = (run net s (k+1)).frontier :: (track net s k).levels := by
  simp only [track,track_final,run,step]

omit [DecidableEq V] in
theorem ones (l : List V) :
    (l.map (fun _ => (1 : Nat))).sum = l.length := by
  induction l <;> simp_all [Nat.add_comm]

omit [DecidableEq V] in
theorem expansion_size (hi : Invariant G w π s n st) (net : Network V) :
    (expand net st).length = (st.frontier.map (fun x => (net x).length)).sum := by
  rw [expand,List.length_flatMap]
  refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
  have ⟨hr,hl⟩ := (hi.layer _).mp hx
  simp [arcs,hi.reached hr hl.le]

omit [DecidableEq V] in
theorem twice (l : List V) (f : V → Nat) :
    (l.map (fun x => 2*f x)).sum = 2 * (l.map f).sum := by
  induction l <;> simp_all [Nat.mul_add]

def visits (net : Network V) (x : V) := 1 + 2*(net x).length

theorem work_eq (hg : Generated G w π) (hnet : Represents G w net) (s : V) (k : Nat) :
    (track net s k).work = k + 1 +
      ∑ i ∈ Finset.range k, ((run net s i).frontier.map (visits net)).sum := by
  induction k with
  | zero => simp [track]
  | succ k ih =>
    simp only [track,track_final,ih,Finset.sum_range_succ]
    rw [expansion_size (run_invariant hg hnet _ _) net]
    have h : ((run net s k).frontier.map (visits net)).sum =
        (run net s k).frontier.length +
        2 * ((run net s k).frontier.map (fun x => (net x).length)).sum := by
      unfold visits
      rw [List.sum_map_add,ones,twice]
    rw [h]
    omega

theorem level_work_eq (net : Network V) (s : V) (k : Nat) :
    ((track net s k).levels.map List.length).sum =
      ∑ i ∈ Finset.range (k+1), ((run net s i).frontier.map (fun _ => (1 : Nat))).sum := by
  induction k with
  | zero => simp [track,run,initial]
  | succ k ih =>
    rw [track_levels,List.map_cons,List.sum_cons,ih,Finset.sum_range_succ _ (k+1),ones,Nat.add_comm]

theorem disjoint_bound [Fintype V] (hg : Generated G w π) (hnet : Represents G w net)
    (s : V) (k : Nat) (f : V → Nat) :
    (∑ i ∈ Finset.range k, ((run net s i).frontier.map f).sum) ≤ ∑ x, f x := by
  let pieces := fun i => (run net s i).frontier.toFinset
  have pd : (↑(Finset.range k) : Set Nat).PairwiseDisjoint pieces := by
    intro i _ j _ hne
    apply Finset.disjoint_left.mpr
    intro x hi hj
    have ei := ((run_invariant hg hnet s i).layer x).mp (List.mem_toFinset.mp hi)
    have ej := ((run_invariant hg hnet s j).layer x).mp (List.mem_toFinset.mp hj)
    exact hne (ei.2.symm.trans ej.2)
  calc
    _ = ∑ i ∈ Finset.range k, ∑ x ∈ pieces i, f x :=
      Finset.sum_congr rfl fun i _ => (List.sum_toFinset f (run_invariant hg hnet s i).nodup).symm
    _ = ∑ x ∈ (Finset.range k).biUnion pieces, f x := (Finset.sum_biUnion pd).symm
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

omit [DecidableEq V] in
def volume [Fintype V] (net : Network V) := ∑ x, (net x).length

theorem track_work [Fintype V] (hg : Generated G w π) (hnet : Represents G w net)
    (s : V) (k : Nat) : (track net s k).work ≤ k+1 + Fintype.card V + 2 * volume net := by
  rw [work_eq hg hnet]
  have h := disjoint_bound hg hnet s k (visits net)
  simp only [visits,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,
    Nat.mul_one,two_mul] at h
  unfold volume
  rw [two_mul]
  unfold visits at *
  simp only [two_mul] at *
  omega

theorem track_level_work [Fintype V] (hg : Generated G w π) (hnet : Represents G w net)
    (s : V) (k : Nat) :
    ((track net s k).levels.map List.length).sum ≤ Fintype.card V := by
  rw [level_work_eq]
  simpa using disjoint_bound hg hnet s (k+1) (fun _ => 1)

theorem track_length (net : Network V) (s : V) (k : Nat) :
    (track net s k).levels.length = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [track_levels,List.length_cons,ih]

end RestorableShortestPaths.BFS
