import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open SimpleGraph
namespace Oracle
variable {V : Type} {G : SimpleGraph V} {r a b u v : V}

/-- Definition 7. Reachability matters since mathlib's natural distance defaults to zero. -/
def Bet (G : SimpleGraph V) (r a v : V) : Prop :=
  G.Reachable r a ∧ G.Reachable a v ∧ G.dist r a + G.dist a v = G.dist r v

theorem bet_path : Bet G r a v ↔
    ∃ p : G.Walk r v, p.IsPath ∧ p.length = G.dist r v ∧ a ∈ p.support := by
  classical
  constructor
  · rintro ⟨ha,hv,e⟩
    obtain ⟨p,hp⟩ := ha.exists_walk_length_eq_dist
    obtain ⟨q,hq⟩ := hv.exists_walk_length_eq_dist
    have l : (p.append q).length = G.dist r v := by rw [Walk.length_append,hp,hq,e]
    exact ⟨_, (p.append q).isPath_of_length_eq_dist l, l,
      (Walk.mem_support_append_iff _ _).2 (.inl p.end_mem_support)⟩
  · rintro ⟨p,_,hp,h⟩
    let l := p.takeUntil a h
    let q := p.dropUntil a h
    have e : l.length + q.length = G.dist r v := by rw [← Walk.length_append,p.take_spec h,hp]
    exact ⟨l.reachable,q.reachable,le_antisymm (e ▸ Nat.add_le_add (G.dist_le l) (G.dist_le q))
      (l.reachable.dist_triangle_left v)⟩

@[simp] theorem endpoint : Bet G r r v ↔ G.Reachable r v := by
  simp [Bet]

theorem Bet.last (h : G.Reachable r v) : Bet G r v v := by simp [Bet,h]

theorem Bet.rev (h : Bet G r a v) : Bet G v a r := by
  refine ⟨h.2.1.symm,h.1.symm,?_⟩
  rw [dist_comm (u := v) (v := a),dist_comm (u := a) (v := r),dist_comm (u := v) (v := r), Nat.add_comm,h.2.2]

theorem Bet.join (h : Bet G r a b) (k : Bet G r b v) : Bet G r a v ∧ Bet G a b v := by
  have := h.2.1.dist_triangle_left v
  have := h.1.dist_triangle_left v
  have := h.2.2
  have := k.2.2
  exact ⟨⟨h.1,h.2.1.trans k.2.1,by omega⟩,⟨h.2.1,k.2.1,by omega⟩⟩

theorem Bet.insert (h : Bet G r a v) (k : Bet G a b v) : Bet G r b v ∧ Bet G r a b :=
  ⟨(k.rev.join h.rev).1.rev,(k.rev.join h.rev).2.rev⟩

theorem Bet.strict (h : Bet G r a v) (ne : a ≠ v) : G.dist r a < G.dist r v := by
  have := h.2.1.pos_dist_of_ne ne
  have := h.2.2
  omega

theorem first (h : G.Reachable r v) (ne : r ≠ v) :
    ∃ a, G.Adj r a ∧ Bet G r a v := by
  obtain ⟨p,hp⟩ := h.exists_walk_length_eq_dist
  cases p with
  | nil => exact (ne rfl).elim
  | @cons _ a _ e q =>
    exact ⟨a,e,bet_path.mpr ⟨_, (Walk.cons e q).isPath_of_length_eq_dist hp,hp,
      by simp⟩⟩

/-- Definitions 1,2,5,8. Restrict to the root component, as required for finite layers. -/
structure Star (G : SimpleGraph V) (r : V) (X : Finset V) : Prop where
  root : r ∈ X
  reach : ∀ {v}, v ∈ X → G.Reachable r v
  closed : ∀ {u v}, v ∈ X → Bet G r u v → u ∈ X

noncomputable section
open Classical
def desc (G : SimpleGraph V) (r : V) (X : Finset V) (a : V) :=
  X.filter (Bet G r a)

@[simp] theorem mem_desc {X : Finset V} : v ∈ desc G r X a ↔ v ∈ X ∧ Bet G r a v :=
  Finset.mem_filter

def Parent (G : SimpleGraph V) (r u v : V) :=
  G.Adj u v ∧ G.dist r u + 1 = G.dist r v

variable {X : Finset V}
theorem Star.parent (S : Star G r X) (hv : v ∈ X) (ne : v ≠ r) :
    ∃ a ∈ X, Parent G r a v ∧ Bet G r a v := by
  obtain ⟨a,e,h⟩ := first (S.reach hv).symm ne
  exact ⟨a,S.closed hv h.rev,⟨e.symm,by rw [← dist_eq_one_iff_adj.mpr e.symm,h.rev.2.2]⟩,h.rev⟩

theorem Star.depth_le {v : V} {H : SimpleGraph V} (S : Star G r X) (T : Star H r X)
    (h : ∀ u ∈ X, ∀ v ∈ X, Bet G r u v → Bet H r u v)
    (hv : v ∈ X) : G.dist r v ≤ H.dist r v := by
  by_cases ne : v = r
  · simp [ne]
  obtain ⟨a,ha,pa,ba⟩ := S.parent hv ne
  have lt := (h a ha v hv ba).strict pa.1.ne
  have ih := Star.depth_le (v := a) S T h ha
  have := pa.2
  omega
termination_by G.dist r v
decreasing_by exact ba.strict pa.1.ne

end
end Oracle
