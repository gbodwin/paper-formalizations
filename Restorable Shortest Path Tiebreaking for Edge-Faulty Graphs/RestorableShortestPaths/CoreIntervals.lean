import Std

/-!
# Interval minima for replacement paths

A candidate [lo,hi) contributes a cost to each edge index in that interval.
The persistent binary tree stores pending minima at fully covered nodes.
The second projection of `update` counts visited tree nodes, including
rejected children. Only the two interval boundaries can split a node.
-/

namespace RestorableShortestPaths.Interval

structure Offer where
  lo : Nat
  hi : Nat
  cost : Nat
  deriving Repr, DecidableEq

def Hit (x : Option Nat) (d : Nat) : Prop := ∃ k, x = some k ∧ k ≤ d

def Offer.applies (o : Offer) (i d : Nat) : Prop := o.lo ≤ i ∧ i < o.hi ∧ o.cost ≤ d

def combine : Option Nat → Option Nat → Option Nat
  | none, x => x
  | x, none => x
  | some x, some y => some (min x y)

@[simp] theorem hit_none {d : Nat} : ¬ Hit none d := by simp [Hit]

@[simp] theorem hit_some {x d : Nat} : Hit (some x) d ↔ x ≤ d := by simp [Hit]

@[simp] theorem hit_combine {x y : Option Nat} {d : Nat} :
    Hit (combine x y) d ↔ Hit x d ∨ Hit y d := by
  cases x <;> cases y <;> simp [combine] <;> omega

theorem hit_ext {x y : Option Nat} (h : ∀ d, Hit x d ↔ Hit y d) : x = y := by
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some y => exact False.elim (hit_none ((h y).mpr (hit_some.mpr (Nat.le_refl _))))
  | some x =>
    cases y with
    | none => exact False.elim (hit_none ((h x).mp (hit_some.mpr (Nat.le_refl _))))
    | some y =>
      have h₁ := hit_some.mp ((h x).mp (hit_some.mpr (Nat.le_refl _)))
      have h₂ := hit_some.mp ((h y).mpr (hit_some.mpr (Nat.le_refl _)))
      rw [Nat.le_antisymm h₁ h₂]

inductive Tree where
  | empty
  | node (tag : Option Nat) (left right : Tree)
  deriving Repr

def tag : Tree → Option Nat
  | .empty => none
  | .node t _ _ => t

def left : Tree → Tree
  | .empty => .empty
  | .node _ l _ => l

def right : Tree → Tree
  | .empty => .empty
  | .node _ _ r => r

def mark (t : Tree) (v : Nat) : Tree := .node (combine (tag t) (some v)) (left t) (right t)

def lookup : Nat → Nat → Tree → Nat → Option Nat
  | 0, _, t, _ => tag t
  | k+1, a, t, i =>
    let mid := a + 2 ^ k
    combine (tag t) (if i < mid then lookup k a (left t) i else lookup k mid (right t) i)

def update (o : Offer) : Nat → Nat → Tree → Tree × Nat
  | 0, a, t => (if o.lo ≤ a ∧ a < o.hi then mark t o.cost else t,1)
  | k+1, a, t =>
    let mid := a + 2 ^ k
    let stop := mid + 2 ^ k
    if o.hi ≤ a ∨ stop ≤ o.lo then (t,1)
    else if o.lo ≤ a ∧ stop ≤ o.hi then (mark t o.cost,1)
    else
      let l := update o k a (left t)
      let r := update o k mid (right t)
      (.node (tag t) l.1 r.1,1 + l.2 + r.2)

theorem lookup_empty (h a i : Nat) : lookup h a .empty i = none := by
  induction h generalizing a with
  | zero => rfl
  | succ k ih => simp [lookup,tag,left,right,ih,combine]

theorem lookup_mark (h a i d v : Nat) (t : Tree) :
    Hit (lookup h a (mark t v) i) d ↔ Hit (lookup h a t i) d ∨ v ≤ d := by
  cases h with
  | zero => simp [lookup,mark,tag]
  | succ k =>
    simp only [lookup,mark,tag,left,right,hit_combine,hit_some]
    grind

private theorem split_pow (k : Nat) : 2 ^ (k+1) = 2 ^ k + 2 ^ k := by
  rw [Nat.pow_succ,Nat.mul_two]

theorem lookup_update (o : Offer) (h a i d : Nat) (t : Tree) (hl : a ≤ i) (hu : i < a + 2^h) :
    Hit (lookup h a (update o h a t).1 i) d ↔ Hit (lookup h a t i) d ∨ o.applies i d := by
  unfold Offer.applies
  induction h generalizing a t with
  | zero =>
    have hh : a = i := by simp only [Nat.pow_zero] at hu; omega
    subst i
    rw [update]
    split
    · rw [lookup_mark]
      grind
    · simp only
      grind
  | succ k ih =>
    rw [split_pow] at hu
    simp only [update]
    split
    · grind
    split
    · rw [lookup_mark]
      grind
    simp only [lookup,tag,left,right,hit_combine]
    by_cases hmid : i < a + 2 ^ k
    · rw [ite_eq_left hmid,ite_eq_left hmid,ih a _ hl hmid]
      grind
    · rw [ite_eq_right hmid,ite_eq_right hmid,ih (a + 2 ^ k) _ (by omega) (by omega)]
      grind

def interior (a b x : Nat) : Nat := if a < x ∧ x < b then 1 else 0

private theorem disjoint_halves (a m b x : Nat) (ham : a ≤ m) (hmb : m ≤ b) :
    interior a m x + interior m b x ≤ interior a b x := by
  unfold interior
  split <;> split <;> split <;> omega

private theorem partial_bound (o : Offer) (h a : Nat) (t : Tree) :
    (update o h a t).2 ≤ 1 + 2 * h *
      (interior a (a + 2^h) o.lo + interior a (a + 2^h) o.hi) := by
  induction h generalizing a t with
  | zero => simp [update]
  | succ k ih =>
    rw [split_pow,← Nat.add_assoc]
    simp only [update]
    split
    · omega
    split
    · omega
    rename_i h₁ h₂
    let m := a + 2 ^ k
    let b := m + 2 ^ k
    have ha : a ≤ m := Nat.le_add_right _ _
    have hb : m ≤ b := Nat.le_add_right _ _
    have ht : 1 ≤ interior a b o.lo + interior a b o.hi := by
      unfold interior b m
      split <;> split <;> omega
    have hsum : (interior a m o.lo + interior a m o.hi) +
        (interior m b o.lo + interior m b o.hi) ≤ interior a b o.lo + interior a b o.hi := by
      have := disjoint_halves a m b o.lo ha hb
      have := disjoint_halves a m b o.hi ha hb
      omega
    have hmul := Nat.mul_le_mul_left (2*k) hsum
    rw [Nat.mul_add (2*k)] at hmul
    have hleft := ih a (left t)
    have hright := ih m (right t)
    rw [Nat.mul_succ,Nat.add_mul]
    dsimp only [b,m] at ht hmul hright
    omega

theorem update_work (o : Offer) (h a : Nat) (t : Tree) :
    (update o h a t).2 ≤ 1 + 4 * h := by
  have h₂ : interior a (a + 2^h) o.lo + interior a (a + 2^h) o.hi ≤ 2 := by
    unfold interior
    split <;> split <;> omega
  have := Nat.mul_le_mul_left (2*h) h₂
  have := partial_bound o h a t
  omega

def build (h : Nat) : List Offer → Tree × Nat
  | [] => (.empty,0)
  | o :: os =>
    let t := build h os
    let next := update o h 0 t.1
    (next.1,next.2 + t.2)

theorem build_work (h : Nat) (os : List Offer) :
    (build h os).2 ≤ os.length * (1 + 4 * h) := by
  induction os with
  | nil => simp [build]
  | cons o os ih =>
    rw [build,List.length_cons,Nat.succ_mul]
    have := update_work o h 0 (build h os).1
    omega

theorem lookup_build (h i d : Nat) (os : List Offer) (hi : i < 2^h) :
    Hit (lookup h 0 (build h os).1 i) d ↔ ∃ o ∈ os, o.applies i d := by
  induction os with
  | nil => simp [build,lookup_empty]
  | cons o os ih =>
    rw [build]
    simp only [lookup_update o h 0 i d _ (Nat.zero_le _) (by omega),ih,List.mem_cons]
    grind

end RestorableShortestPaths.Interval
