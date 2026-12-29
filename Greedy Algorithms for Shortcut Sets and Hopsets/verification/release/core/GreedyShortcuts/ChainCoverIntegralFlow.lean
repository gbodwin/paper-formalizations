import GreedyShortcuts.ChainCoverSplitNetwork
import GreedyShortcuts.ChainValidity

/-! Integral flows on the split network and their unit-path representation.
The capacities are fixed while a unit of the demand is removed. -/
namespace GreedyShortcuts.ChainCoverFlow

open DirectedPaths CanonicalSegments SimpleGraph Finset
open LinearDistancePreservers.ConsistentTiebreaking

variable {V : Type*} [Fintype V] [DecidableEq V]

structure Flow (G : V → V → Prop) (cap value : ℕ) where
  amount : Vertex V → Vertex V → ℕ
  bounded : ∀ x y, amount x y ≤ capacity G cap x y
  balance : ∀ x,
    (∑ y, amount x y) + (if x = .sink then value else 0) =
    (∑ y, amount y x) + (if x = .source then value else 0)

namespace Flow

variable {G : V → V → Prop} {cap value : ℕ} (f : Flow G cap value)

def supportEdge (x y : Vertex V) : Prop := 0 < f.amount x y

def supportVertex (x : Vertex V) : Prop :=
  ∃ y, f.supportEdge x y ∨ f.supportEdge y x

theorem edge_of_positive {x y : Vertex V} (h : f.supportEdge x y) : edge G x y := by
  classical
  by_contra hn
  have hb := f.bounded x y
  rw [capacity,ite_eq_right hn] at hb
  exact (Nat.not_lt_of_ge hb) h

theorem amount_eq_zero {x y : Vertex V} (h : ¬ edge G x y) : f.amount x y = 0 :=
  Nat.eq_zero_of_not_pos (fun hpos => h (f.edge_of_positive hpos))

def marked : Finset V :=
  univ.filter (fun v => 0 < f.amount (Vertex.entry v) (Vertex.mark v))

@[simp] theorem mem_marked (v : V) :
    v ∈ f.marked ↔ f.supportEdge (Vertex.entry v) (Vertex.mark v) := by
  simp [marked,supportEdge]

theorem mark_support (v : V) : f.supportVertex (Vertex.mark v) ↔ v ∈ f.marked := by
  classical
  have hi : (∑ x, f.amount x (Vertex.mark v)) = f.amount (Vertex.entry v) (Vertex.mark v) := by
    apply Finset.sum_eq_single (Vertex.entry v)
    · intro x _ hne
      exact f.amount_eq_zero (fun he => hne ((edge_into_mark G x v).mp he))
    · simp
  have ho : (∑ y, f.amount (Vertex.mark v) y) = f.amount (Vertex.mark v) (Vertex.exit v) := by
    apply Finset.sum_eq_single (Vertex.exit v)
    · intro y _ hne
      exact f.amount_eq_zero (fun he => hne ((edge_out_of_mark G y v).mp he))
    · simp
  have h := f.balance (Vertex.mark v)
  simp only [Vertex.mark,reduceCtorEq,ite_false,add_zero] at h
  change (∑ y, f.amount (Vertex.mark v) y) = (∑ y, f.amount y (Vertex.mark v)) at h
  rw [hi,ho] at h
  constructor
  · rintro ⟨x,hx | hx⟩
    · have hx' := (edge_out_of_mark G x v).mp (f.edge_of_positive hx)
      subst x
      rw [mem_marked,supportEdge,←h]
      exact hx
    · have hx' := (edge_into_mark G x v).mp (f.edge_of_positive hx)
      subst x
      exact (f.mem_marked v).mpr hx
  · intro hv
    exact ⟨Vertex.entry v,Or.inr ((f.mem_marked v).mp hv)⟩

theorem source_outflow : (∑ y, f.amount .source y) = value := by
  have hi : (∑ y, f.amount y .source) = 0 :=
    Finset.sum_eq_zero (fun y _ => f.amount_eq_zero (no_edge_into_source G y))
  simpa [hi] using f.balance .source

end Flow

section PathCount

variable {X : Type*} [DecidableEq X]

/-- The multiplicity of an ordered arc in a native walk. -/
def traverse {s t : X} (p : DWalk s t) (x y : X) : ℕ :=
  match p with
  | .nil => 0
  | @Walk.cons _ _ s u _ _ q => (if x = s ∧ y = u then 1 else 0)+traverse q x y

theorem traverse_eq_zero_of_not_mem {s t : X} {p : DWalk s t} {x y : X}
    (hn : x ∉ p.support) : traverse p x y = 0 := by
  induction p with
  | nil => rfl
  | @cons s u t h q ih =>
    have hs : x ≠ s := fun he => hn (by simp [he])
    have ht : x ∉ q.support := fun hq => hn (by simp [hq])
    simp [traverse,hs,ih ht]

theorem traverse_pos_edge [Fintype X] {R : X → X → Prop} {s t : X} {p : DWalk s t}
    (hp : Allowed R p) {x y : X} (hxy : 0 < traverse p x y) : R x y := by
  induction p with
  | nil => simp [traverse] at hxy
  | @cons s u t h q ih =>
    obtain ⟨he,hq⟩ := (allowed_cons _ h q).mp hp
    by_cases heq : x = s ∧ y = u
    · simpa only [heq.1,heq.2] using he
    · exact ih hq (by simpa [traverse,heq] using hxy)

theorem traverse_le_one {s t : X} {p : DWalk s t} (hp : p.IsPath) (x y : X) :
    traverse p x y ≤ 1 := by
  induction p with
  | nil => simp [traverse]
  | @cons s u t h q ih =>
    obtain ⟨hq,hs⟩ := (Walk.cons_isPath_iff h q).mp hp
    by_cases heq : x = s
    · subst x
      simp only [traverse,true_and,traverse_eq_zero_of_not_mem hs,add_zero]
      split <;> omega
    · simp [traverse,heq,ih hq]

private theorem traverse_terminal_zero {s t : X} (p : DWalk s t) (hp : p.IsPath) (y : X) :
    traverse p t y = 0 := by
  induction p with
  | nil => rfl
  | @cons s u t adj p ih =>
    obtain ⟨hp',hs⟩ := (Walk.cons_isPath_iff adj p).mp hp
    have hn : t ≠ s := fun h => hs (h ▸ p.end_mem_support)
    simp [traverse,hn,ih hp']

/-- A single dart closing a simple return walk uses each ordered dart
at most once, including in a directed two-cycle. -/
theorem traverse_simple_cycle_le_one {s u : X} (adj : (⊤ : SimpleGraph X).Adj s u)
    (p : DWalk u s) (hp : p.IsPath) (x y : X) : traverse (.cons adj p) x y ≤ 1 := by
  by_cases hx : x = s
  · subst x
    simp only [traverse,traverse_terminal_zero p hp,true_and,add_zero]
    split <;> omega
  · simpa only [traverse,hx,false_and,ite_false,zero_add] using traverse_le_one hp x y

theorem traverse_append {s u t : X} (p : DWalk s u) (q : DWalk u t) (x y : X) :
    traverse (p.append q) x y = traverse p x y+traverse q x y := by
  induction p with
  | nil => simp [traverse]
  | cons h p ih => simp [Walk.cons_append,traverse,ih,Nat.add_assoc]

variable [Fintype X]

theorem traverse_balance {s t : X} (p : DWalk s t) (x : X) :
    (∑ y, traverse p x y) + (if x=t then 1 else 0) =
    (∑ y, traverse p y x) + (if x=s then 1 else 0) := by
  induction p with
  | nil => simp [traverse]
  | @cons s u t h q ih =>
    have hout : (∑ y : X, if x=s ∧ y=u then 1 else 0) = (if x=s then 1 else 0) := by
      by_cases hx : x=s <;> simp [hx]
    have hin : (∑ y : X, if y=s ∧ x=u then 1 else 0) = (if x=u then 1 else 0) := by
      by_cases hx : x=u <;> simp [hx]
    simp only [traverse,Finset.sum_add_distrib,hout,hin]
    omega

end PathCount

end GreedyShortcuts.ChainCoverFlow
