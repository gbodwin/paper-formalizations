import Oracle.WeightedTree
import Oracle.Bridges

namespace Oracle.Weighted
open SimpleGraph Finset Classical
noncomputable section
variable {V A : Type} {G : Net V} {X : Finset V} {r a b v : V} {T : V → V → Prop}

theorem Spanning.increase (t : Spanning G r X T) (e : T a b) :
    G.dist r a < G.dist r b := by
  have h := (t.arc e).2.2
  exact h.2.1.strict h.1

theorem Spanning.acyclic (t : Spanning G r X T) (e : Relation.TransGen T a b) :
    G.dist r a < G.dist r b := by
  induction e with
  | single h => exact t.increase h
  | tail _ h ih => exact ih.trans (t.increase h)

/-- The output paths realize the minimum weight in the full graph. -/
theorem Spanning.path (t : Spanning G r X T) (hv : v ∈ X) :
    ∃ p : G.graph.Walk r v, Follows T p ∧ p.IsPath ∧ G.cost p = G.dist r v := by
  let ok (z : V) := ∃ p : G.graph.Walk r z, Follows T p ∧ p.IsPath ∧ G.cost p = G.dist r z
  by_contra bad
  obtain ⟨z,hz,mn⟩ := exists_min_image (X.filter fun z => ¬ok z) (G.dist r)
    ⟨v,mem_filter.mpr ⟨hv,bad⟩⟩
  obtain ⟨h,n⟩ := mem_filter.mp hz
  by_cases e : z = r
  · subst z
    exact n ⟨.nil,.nil _,.nil,(G.zero _).symm⟩
  obtain ⟨u,f,_⟩ := t.total h e
  obtain ⟨hu,_,c⟩ := t.arc f
  obtain ⟨edge,len⟩ := c.edge
  have o : ok u := by_contra fun no =>
    (t.increase f).not_ge (mn u (mem_filter.mpr ⟨hu,no⟩))
  obtain ⟨p,d,_,l⟩ := o
  have cost : G.cost (p.append (.cons edge .nil)) = G.dist r z := by
    rw [G.append,l,Net.cost,Net.cost,add_zero,len]
  exact n ⟨_,d.extend edge f,G.shortest _ cost,cost⟩

abbrev Net.twice (G : Net V) : Net V where
  graph := G.graph
  finite := G.finite
  W := G.W
  w := fun a b => G.w a b + G.w a b
  sym a b := by rw [G.sym a b]
  pos h := add_pos (G.pos h) (G.pos h)

theorem Net.twice_cost (G : Net V) (p : G.graph.Walk a b) :
    G.twice.cost p = G.cost p + G.cost p := by
  induction p with
  | nil => simp [Net.cost]
  | @cons x y z h p ih =>
    change (G.w x y + G.w x y) + G.twice.cost p = (G.w x y + G.cost p) + (G.w x y + G.cost p)
    rw [ih, add_add_add_comm]

theorem Net.twice_dist (G : Net V) (h : G.Reachable a b) :
    G.twice.dist a b = G.dist a b + G.dist a b := by
  obtain ⟨p,e⟩ := G.attain h
  obtain ⟨q,z⟩ := G.twice.attain h
  exact le_antisymm ((G.twice.below p).trans_eq (by rw [G.twice_cost,e]))
    ((add_le_add (G.below q) (G.below q)).trans_eq ((G.twice_cost q).symm.trans z))

theorem Net.same_bits (G : Net V) : Bet G.twice = Bet G := by
  funext x m y
  apply propext
  rw [Bet,Bet]
  apply and_congr_right
  intro h
  apply and_congr_right
  intro k
  rw [G.twice_dist h,G.twice_dist k,G.twice_dist (h.trans k)]
  constructor
  · intro e
    exact le_antisymm (le_of_not_gt fun gt => (add_lt_add gt gt).ne
      (by rw [← e]; exact add_add_add_comm _ _ _ _)) (G.triangle h k)
  · intro e
    rw [← e]
    exact add_add_add_comm _ _ _ _

theorem Program.same_pay {k : ℕ} (t : Program V A k) (G : Net V) (f : A → ℚ) :
    t.E G.twice f = t.E G f := by
  induction t with
  | ret => rfl
  | ask x y z t u it iu =>
    simp only [Program.E,it,iu]
    by_cases h : Bet G x y z
    · have h' : Bet G.twice x y z := by rw [G.same_bits]; exact h
      simp [h,h']
    · have h' : ¬Bet G.twice x y z := by rw [G.same_bits]; exact h
      simp [h,h']
  | draw s h f ih => simp only [Program.E,ih]

/-- Every estimator errs with probability at least half on one rescaling. -/
theorem unidentifiable (G : Net V) (edge : G.Adj a b) {k : ℕ}
    (t : Program V G.W k) :
    (1:ℚ)/2 ≤ t.E G (fun x => bit (x ≠ G.w a b)) ∨
    (1:ℚ)/2 ≤ t.E G.twice (fun x => bit (x ≠ G.w a b + G.w a b)) := by
  rw [t.same_pay G (fun x => bit (x ≠ G.w a b + G.w a b))]
  have n : G.w a b ≠ G.w a b + G.w a b := (lt_add_of_pos_right _ (G.pos edge)).ne
  have z : 1 ≤ t.E G (fun x => bit (x ≠ G.w a b) + bit (x ≠ G.w a b + G.w a b)) := by
    apply (t.const (G := G) 1).symm.le.trans
    apply Program.mono
    intro x
    by_cases h : x = G.w a b
    · simp [bit,h,n]
    · simpa [bit,h] using bit₀ (x ≠ G.w a b + G.w a b)
  rw [Program.addE] at z
  by_cases h : (1:ℚ)/2 ≤ t.E G (fun x => bit (x ≠ G.w a b))
  · exact .inl h
  · exact .inr (by linarith)
end
end Oracle.Weighted
