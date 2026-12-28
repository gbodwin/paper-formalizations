import RestorableShortestPaths.AppendixFinite

namespace RestorableShortestPaths.AppendixTree
variable {ds : List ℕ}

def Leaf.rank : {ds : List ℕ} → Leaf ds → ℕ
  | _,.stop => 0
  | _::ds,.branch i p => i.val*ds.prod+p.rank

theorem rank_lt (p : Leaf ds) : p.rank < ds.prod := by
  induction p with
  | stop => decide
  | @branch d ds i p ih =>
    simp only [Leaf.rank,List.prod_cons]
    have h := Nat.mul_le_mul_right ds.prod (show i.val+1 ≤ d from i.isLt)
    rw [Nat.succ_mul] at h
    omega

theorem rank_before (p q : Leaf ds) : p.before q ↔ p.rank < q.rank := by
  induction p with
  | stop => cases q; simp [Leaf.before,Leaf.rank]
  | @branch d ds i p ih =>
    cases q with
    | branch j q =>
      simp only [Leaf.before,Leaf.rank]
      have step (x y : Fin d) (hx : x<y) : x.val*ds.prod+ds.prod ≤ y.val*ds.prod := by
        rw [←Nat.succ_mul]
        exact Nat.mul_le_mul_right ds.prod hx
      have h1 := rank_lt p
      have h2 := rank_lt q
      by_cases he : i=j
      · subst j; simp [ih]
      · rcases lt_or_gt_of_ne he with h|h
        · simp only [h,true_or,true_iff]; have := step _ _ h; omega
        · have hi : ¬ i<j := not_lt_of_gt h
          simp only [hi,he,false_and,false_or,false_iff]
          have := step _ _ h; omega

theorem rank_injective : Function.Injective (@Leaf.rank ds) := by
  intro p
  induction p with
  | stop => intro q; cases q; simp
  | @branch d ds i p ih =>
    intro q h
    cases q with
    | branch j q =>
      have hij : i=j := by
        by_contra hn
        rcases lt_or_gt_of_ne hn with ht|ht
        · have hc := (rank_before (.branch i p) (.branch j q)).mp (.inl ht); omega
        · have hc := (rank_before (.branch j q) (.branch i p)).mp (.inl ht); omega
      subst j
      simp only [Leaf.rank,Nat.add_left_cancel_iff] at h
      rw [ih h]

/-- The priority of the final bipartite edge decreases strictly as the
leaf index increases. Only terminal words are queried in the construction. -/
noncomputable def priority (ds : List ℕ) (w : Node) : ℕ := by
  classical
  exact if h : ∃ p : Leaf ds, p.word=w then ds.prod-1-h.choose.rank else 0

theorem priority_word (p : Leaf ds) : priority ds p.word=ds.prod-1-p.rank := by
  classical
  let h : ∃ q : Leaf ds, q.word=p.word := ⟨p,rfl⟩
  simp only [priority,dite_eq_left h]
  rw [Comb.words_distinct h.choose_spec]

theorem priority_bound (w : Node) : priority ds w ≤ ds.prod := by
  classical
  unfold priority
  split <;> omega

theorem priority_strict {p q : Leaf ds} (h : p.before q) : priority ds q.word < priority ds p.word := by
  rw [priority_word,priority_word]
  have h1 := (rank_before p q).mp h
  have h2 := rank_lt q
  omega

end RestorableShortestPaths.AppendixTree
