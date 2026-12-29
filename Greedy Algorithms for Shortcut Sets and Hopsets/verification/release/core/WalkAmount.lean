import RowsAt
namespace ShortcutRAM.Dense
open GreedyShortcuts ChainCoverFlow DirectedPaths Pre CanonicalSegments SimpleGraph
open LinearDistancePreservers.ConsistentTiebreaking
variable {c : Config} {m t u : Mem} {d a k r : ℕ}
variable {f : Flow (graph c) k (r+1)} {x y : Node c} {p : DWalk (.source : Node c) x}

def trace (p : DWalk (.source : Node c) x) := p.support.filterMap Vertex.asMark
theorem trace_bound (ac : Acyclic (graph c)) (hp : Allowed (ChainCoverFlow.edge (graph c)) p) :
    (trace p).length ≤ c.n := by
  have nd := (ChainDistance.Context.allowed_isPath (split_acyclic ac) p hp).support_nodup
  have nodup : (trace p).Nodup := nd.filterMap (by
    intro a b v ha hb
    exact (Vertex.asMark_eq_some.mp ha).trans (Vertex.asMark_eq_some.mp hb).symm)
  simpa using nodup.length_le_card

def Used (f : Flow (graph c) k (r+1)) (m : Mem) (p : DWalk (.source : Node c) x) :=
  ∀ a b, amount c m a b + ChainCoverFlow.traverse p a b = f.amount a b

theorem residual_balance (h : Used f m p) (a : Node c) :
    (∑ b, amount c m a b) + (if a = .sink then r+1 else 0) =
      (∑ b, amount c m b a) + (if a = .source then r else 0) + (if a=x then 1 else 0) := by
  have out : (∑ b, amount c m a b) + (∑ b, ChainCoverFlow.traverse p a b) =
      ∑ b,f.amount a b := by rw [← Finset.sum_add_distrib];exact Finset.sum_congr rfl (fun b _ => h a b)
  have inn : (∑ b, amount c m b a) + (∑ b, ChainCoverFlow.traverse p b a) =
      ∑ b,f.amount b a := by rw [← Finset.sum_add_distrib];exact Finset.sum_congr rfl (fun b _ => h b a)
  have hb := f.balance a
  have hp := traverse_balance p a
  split_ifs at * <;> omega

theorem can_advance (h : Used f m p) (ne : x ≠ .sink) :
    ∃ y, amount c m x y ≠ 0 := by
  have b := residual_balance h x
  rw [ite_eq_right ne,ite_eq_left rfl] at b
  by_contra bad
  rw [Finset.sum_eq_zero (fun y _ => by by_contra h; exact bad ⟨y,h⟩)] at b
  omega

theorem backward_step (h : Used f m p) (pos : amount c m x y ≠ 0) :
    ChainCoverFlow.edge (graph c) x y := by
  have e := h x y
  exact f.edge_of_positive (show 0 < f.amount x y by omega)

def more (p : DWalk (.source : Node c) x) {y : Node c} (adj : (⊤ : SimpleGraph (Node c)).Adj x y) :=
  p.append (.cons adj .nil)

theorem more_allowed (hp : Allowed (ChainCoverFlow.edge (graph c)) p)
    (adj : (⊤ : SimpleGraph (Node c)).Adj x y) (e : ChainCoverFlow.edge (graph c) x y) :
    Allowed (ChainCoverFlow.edge (graph c)) (more p adj) :=
  (allowed_append _ _ _).mpr ⟨hp,(allowed_cons _ _ _).mpr ⟨e,allowed_nil _ _⟩⟩

theorem used_more (h : Used f m p) (adj : (⊤ : SimpleGraph (Node c)).Adj x y)
    (st : afterStep c m t x y d) : Used f t (more p adj) := by
  intro a b
  rw [st.2.2.2,more,traverse_append,ChainCoverFlow.traverse,ChainCoverFlow.traverse,← h a b]
  by_cases eq : x=a ∧ y=b
  · obtain ⟨rfl,rfl⟩ := eq
    have := st.1
    simp only [ite_true,true_and];omega
  have neq : ¬(a=x ∧ b=y) := fun e => eq ⟨e.1.symm,e.2.symm⟩
  rw [ite_eq_right eq,ite_eq_right neq];omega

def leftover {p : UnitPath (Fin c.n)} (h : Used f m p) : Flow (graph c) k r where
  amount := amount c m
  bounded a b := by have := h a b;have := f.bounded a b;omega
  balance a := by
    have e := residual_balance h a
    by_cases eq : a = Vertex.sink
    · subst a;simpa [← Nat.add_assoc] using e
    · simpa [eq] using e
end ShortcutRAM.Dense
