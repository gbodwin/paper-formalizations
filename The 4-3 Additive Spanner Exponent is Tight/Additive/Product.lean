import Additive.Base
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! Alternating product and obstacle graph. The tags of the two
incident arcs own a turn. The mask keeps turns with enabled tags. -/
namespace AdditiveLB
open Base SimpleGraph
abbrev Arc (V P : Type) (k : ℕ) := Bool × P × Fin k × V
abbrev Node (V P : Type) (k : ℕ) := Arc V P k × Fin (radius k + 1)
variable {V P : Type} {k : ℕ} (B : Base V P k)
variable (a b : Arc V P k) (r : P × P)

def origin : Bool × V × V :=
  let u := B.pos a.2.1 a.2.2.1
  if a.1 then (true,a.2.2.2,u) else (false,u,a.2.2.2)

def dest : Bool × V × V :=
  let u := B.pos a.2.1 (a.2.2.1.val+1)
  if a.1 then (false,a.2.2.2,u) else (true,u,a.2.2.2)

def left : Node V P k := (a,⟨0,Nat.succ_pos _⟩)
def right : Node V P k := (a,⟨radius k,Nat.lt_succ_self _⟩)

def tag : P × P :=
  if a.1 then (b.2.1,a.2.1) else (a.2.1,b.2.1)

theorem apart : right a ≠ left b := by
  intro h
  have t := congrArg (fun x : Node V P k ↦ x.2.val) h
  simp [right,left,radius] at t

variable (M : Set (P × P))
inductive Link : Node V P k → Node V P k → Prop
  | step (x y : Node V P k) (e : x.1 = y.1) (h : x.2.val + 1 = y.2.val) : Link x y
  | start (a b : Arc V P k) (e : origin B a = origin B b) : Link (left a) (left b)
  | finish (a b : Arc V P k) (e : dest B a = dest B b) : Link (right a) (right b)
  | turn (a b : Arc V P k) (e : dest B a = origin B b) (on : tag a b ∈ M) :
      Link (right a) (left b)

def graph : SimpleGraph (Node V P k) where
  Adj x y := x ≠ y ∧ (Link B M x y ∨ Link B M y x)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

open Classical
noncomputable section

def fixed (z : Bool × V × V) : ℕ := B.level r.1 z.2.1 + B.level r.2 z.2.2

def hit : Prop := a.2.1 = if a.1 then r.2 else r.1

def low := fixed B r (origin B a) + (if hit a r then 2 else 1 : ℕ)
def high := fixed B r (dest B a) + (if hit a r then 0 else 1 : ℕ)

theorem slope : high B a r ≤ low B a r + radius k ∧
    low B a r ≤ high B a r + radius k := by
  obtain ⟨c,q,i,v⟩ := a
  have hk : 0 < k := Nat.zero_lt_of_lt i.isLt
  cases c
  · simp only [high,low,hit,fixed,dest,origin,Bool.false_eq_true,↓reduceIte]
    by_cases h : q = r.1
    · subst q
      rw [B.level_pos _ _ i.isLt hk, B.level_pos _ _ i.isLt.le hk, Nat.mul_succ]
      simp only [↓reduceIte]
      omega
    · have := B.reverse r.1 q i i.isLt
      have := B.forward r.1 q i i.isLt h
      simp only [h,↓reduceIte]
      omega
  · simp only [high,low,hit,fixed,dest,origin,↓reduceIte]
    by_cases h : q = r.2
    · subst q
      rw [B.level_pos _ _ i.isLt hk, B.level_pos _ _ i.isLt.le hk, Nat.mul_succ]
      simp only [↓reduceIte]
      omega
    · have := B.reverse r.2 q i i.isLt
      have := B.forward r.2 q i i.isLt h
      simp only [h,↓reduceIte]
      omega

def potential (x : Node V P k) :=
  min (low B x.1 r + x.2.val) (high B x.1 r + (radius k - x.2.val))

theorem atLeft : potential B r (left a) = low B a r := by
  simp [potential,left, min_eq_left (slope B a r).2]

theorem atRight : potential B r (right a) = high B a r := by
  simp [potential,right, min_eq_right (slope B a r).1]

theorem hit_tag (e : dest B a = origin B b) (ha : hit a r) (hb : hit b r) :
    tag a b = r := by
  have phase := congrArg Prod.fst e
  cases ea : a.1 <;> cases eb : b.1 <;>
    simp [hit,tag,origin,dest,ea,eb] at ha hb phase ⊢ <;>
    simp [ha,hb]

theorem unit {x y : Node V P k} (off : r ∉ M) (e : Link B M x y) :
    potential B r y ≤ potential B r x + 1 ∧ potential B r x ≤ potential B r y + 1 := by
  cases e with
  | step x y eq h =>
    unfold potential
    rw [eq]
    omega
  | start a b eq =>
    rw [atLeft,atLeft]
    unfold low
    rw [eq]
    split_ifs <;> omega
  | finish a b eq =>
    rw [atRight,atRight]
    unfold high
    rw [eq]
    split_ifs <;> omega
  | turn a b eq on =>
    rw [atLeft,atRight]
    unfold high low
    rw [eq]
    by_cases ha : hit a r
    · have hb : ¬ hit b r := fun hb ↦ off ((hit_tag B a b r eq ha hb) ▸ on)
      simp [ha,hb]
      omega
    · split_ifs <;> omega

theorem lipschitz {X : Type} {G : SimpleGraph X} (f : X → ℕ)
    (h : ∀ x y, G.Adj x y → f y ≤ f x + 1) (x y : X) (d : ℕ) (hd : f x + d ≤ f y) :
    (d : ℕ∞) ≤ G.edist x y := by
  have walk {u v : X} (w : G.Walk u v) : f v ≤ f u + w.length := by
    induction w with
    | nil => simp
    | cons e w ih =>
      have := h _ _ e
      rw [Walk.length_cons]
      omega
  apply le_iInf
  intro w
  have := walk w
  exact ENat.natCast_le_natCast.mpr (by omega)

end
end AdditiveLB
