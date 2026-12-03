import OnlineReachabilityPreservers.HalfSixTerminalRanks

/-! Preserve half-six exclusion with arrival-monotone vertex labels. -/

namespace OnlineReachabilityPreservers

local notation "Before" => SourceAudit.BeforeIn

/-- Use a copy label for each original vertex occurrence. -/
def rankedListVertexPaths {I V : Type*} (paths : I → List V) (rank : I → V → ℕ) (i : I) :
    List (V × ℕ) :=
  (paths i).map fun v => (v, rank i v)

/-- Membership in a ranked row specifies both the original occurrence and its rank. -/
theorem mem_rankedListVertexPaths {I V : Type*} {paths : I → List V} {rank : I → V → ℕ}
    {i : I} {v : V} {k : ℕ} :
    (v,k) ∈ rankedListVertexPaths paths rank i ↔ v ∈ paths i ∧ rank i v = k := by
  simp [rankedListVertexPaths]

/-- For a backward terminal pattern, the two joins at the terminal
cannot both survive if its two required copies differ. -/
theorem rankedListVertexPaths_halfFree_six_of_terminal_joins {I V : Type*}
    [LinearOrder I] [DecidableEq V] {paths : I → List V}
    (simple : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) 6)
    (unique : ∀ {i j x y}, i ≠ j → x ∈ paths i → x ∈ paths j → y ∈ paths i → y ∈ paths j → x = y)
    (rank : I → V → ℕ) (ordered : ∀ v, Monotone (fun i => rank i v))
    (safe : ∀ v (p : HalfSixTerminalPattern paths v), p.cycle 2 < p.cycle 0 →
      rank (p.cycle 2) v = rank p.triangle.river v →
      rank (p.triangle.arc 1) v = rank (p.cycle 0) v →
      rank (p.triangle.arc 1) v = rank p.triangle.river v) :
    HalfBridgeFree (Before (rankedListVertexPaths paths rank)) 6 := by
  let copies := rankedListVertexPaths paths rank
  have project (i : I) : (copies i).map Prod.fst = paths i := by
    simp [copies, rankedListVertexPaths, Function.comp_def]
  have step {i x y} (h : Before copies i x y) : Before paths i x.1 y.1 := by
    have mapped := listBefore_map Prod.fst ((project i).symm ▸ simple i) h
    rw [funext project] at mapped
    exact mapped
  have noReturn {i j x y z} (first : Before copies i x y) (last : Before copies j y z)
      (same : x.1 = z.1) : x = z := by
    have f := step first
    have l : Before paths j y.1 x.1 := same.symm ▸ step last
    by_cases eq : i = j
    · subst j
      exact (lt_asymm f.2.2 l.2.2).elim
    · exact (listBefore_ne f (unique eq f.1 l.2.1 f.2.1 l.1)).elim
  have localRank {i x} (on : x ∈ copies i) : rank i x.1 = x.2 := by
    obtain ⟨v,k⟩ := x
    exact (mem_rankedListVertexPaths.mp on).2
  intro k hk b earlier
  by_cases small : k ≤ 3
  · have five : HalfBridgeFree (Before paths) 5 := fun _ h => free (h.trans (by decide))
    exact (five.split_list_vertices_five_of_no_split_return Prod.fst (fun {_ _ _} => step)
      (fun {_ _ _ _ _} => noReturn)) (by omega) b earlier
  have six : k = 4 := by omega
  subst k
  have terminal := (free.project_half_six_terminal_collision Prod.fst (fun {_ _ _} => step)
    (fun {_ _ _ _ _} => noReturn) b earlier).1
  let v := (b.vertex 5).1
  let p : HalfSixTerminalPattern paths v :=
    HalfSixTerminalPattern.ofBridge b Prod.fst (fun {_ _ _} => step) terminal earlier
  have river : rank p.triangle.river v = (b.vertex 5).2 := localRank b.riverStep.2.1
  have prefixEnd : rank (p.triangle.arc 1) v = (b.vertex 2).2 := by
    change rank (b.arc 1) (b.vertex 5).1 = _
    rw [← terminal]
    exact localRank (b.arcStep 1).2.1
  have out : rank (p.cycle 0) v = (b.vertex 2).2 := by
    change rank (b.arc 2) (b.vertex 5).1 = _
    rw [← terminal]
    exact localRank (b.arcStep 2).1
  have into : rank (p.cycle 2) v = (b.vertex 5).2 := localRank (b.arcStep 4).2.1
  have sameRank : (b.vertex 2).2 = (b.vertex 5).2 := by
    by_cases backward : p.cycle 2 < p.cycle 0
    · exact prefixEnd.symm.trans ((safe v p backward (into.trans river.symm)
        (prefixEnd.trans out.symm)).trans river)
    · have upper : (b.vertex 2).2 ≤ (b.vertex 5).2 := by
        rw [← out, ← into]
        exact ordered v (le_of_not_gt backward)
      have rankOrder : p.triangle.river ≤ p.triangle.arc 1 :=
        le_of_not_gt (free (by decide) p.triangle)
      have lower : (b.vertex 5).2 ≤ (b.vertex 2).2 := by
        rw [← river, ← prefixEnd]
        exact ordered v rankOrder
      exact le_antisymm upper lower
  exact (by decide : (2 : Fin 6) ≠ 5) (b.distinctVertices (Prod.ext terminal sameRank))

end OnlineReachabilityPreservers
