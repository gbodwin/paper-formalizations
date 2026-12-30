import Skeleton
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)

abbrev Local (F J : Alphabet l) (V : Type) := ℕ → Site F J → V → V → Prop

/-- Independently delete edges inside each child. The wire set never changes. -/
inductive Piece (t : ℕ) (E : Local F J V) : Expanded F J t V → Expanded F J t V → Prop
  | inner {i x u v} : 0 < i → i < 2*l → E i x u v →
    Piece t E (put F J t i x u) (put F J t i x v)
  | part {e j} : j<t → Piece t E (wire F J P t e j) (wire F J P t e (j+1))

def graph (t : ℕ) (E : Local F J V) (u v : Expanded F J t V) :=
  Piece F J P t E u v ∨ Piece F J P t E v u

theorem literal (t : ℕ) (E : V → V → Prop) :
    graph F J P t (fun _ _ => E) = Unequal.edge F J P E t := by
  have w (u v : Expanded F J t V) : Piece F J P t (fun _ _ => E) u v ↔ Step F J P E t u v := by
    constructor <;> intro g <;> cases g with
    | inner h k e => exact .inner h k e
    | _ => first | exact .piece (by assumption) | exact .part (by assumption)
  funext u v
  exact propext (or_congr (w u v) (w v u))

def near (x y : ℕ) := x ≤ y+1 ∧ y ≤ x+1
def curve (t a b j : ℕ) := max (a-j) (b-(t-j))

variable (f : ℕ → Site F J → V → ℕ) [Inhabited V]

def raw (t : ℕ) : Expanded F J t V → ℕ
  | .inl (b,x) => f (if b then 2*l else 0) x default
  | .inr (.inl (i,x,w)) => f (i.val+1) x w
  | .inr (.inr _) => 0

def fill (t : ℕ) : Expanded F J t V → ℕ
  | .inr (.inr (e,j)) => curve t (raw F J f t (beginAt F J P t e))
      (raw F J f t (endAt F J P t e)) (j.val+1)
  | w => raw F J f t w

variable (ext : ∀ i, i=0 ∨ i=2*l → ∀ x u v, f i x u=f i x v)

include ext in
theorem placed (t : ℕ) {i : ℕ} (hi : i ≤ 2*l) (x : Site F J) (v : V) :
    raw F J f t (put F J t i x v) = f i x v ∧ fill F J P f t (put F J t i x v) = f i x v := by
  unfold put
  split
  · rename_i h
    change f (i-1+1) x v=_ ∧ f (i-1+1) x v=_
    rw [Nat.sub_add_cancel h.1];exact ⟨rfl,rfl⟩
  rename_i h
  have g : (if decide (i≠0) then 2*l else 0)=i := by simp only [decide_eq_true_eq];split <;> omega
  have r := ext i (by omega) x default v
  change f (if decide (i≠0) then 2*l else 0) x default=_ ∧
    f (if decide (i≠0) then 2*l else 0) x default=_
  rw [g];exact ⟨r,r⟩

def Room (t : ℕ) := ∀ i, i < 2*l → ∀ x y c, goes F J P i x y c →
  f (i+1) y c ≤ f i x c+t ∧ f i x c ≤ f (i+1) y c+t

include ext in
theorem link (g : Room F J P f t) (_ht : 0<t) (e : Bridge F J) {j : ℕ} (h : j≤t) :
    fill F J P f t (wire F J P t e j) =
      curve t (raw F J f t (beginAt F J P t e)) (raw F J f t (endAt F J P t e)) j := by
  have z : ∃ a b, raw F J f t (beginAt F J P t e)=a ∧ raw F J f t (endAt F J P t e)=b ∧
      fill F J P f t (beginAt F J P t e)=a ∧ fill F J P f t (endAt F J P t e)=b ∧ b≤a+t ∧ a≤b+t := by
    rcases e with ⟨i,x,a|b⟩
    · have r := placed F J P f ext t (by omega : 2*i.val ≤ 2*l) x (P.left a)
      have s := placed F J P f ext t (by omega : 2*i.val+1 ≤ 2*l) (plus F x.1 a,x.2) (P.left a)
      exact ⟨_,_,r.1,s.1,r.2,s.2,g _ (by omega) _ _ _ (by
        rw [goes,ite_eq_left (show 2*i.val%2=0 by omega)];exact ⟨a,rfl,rfl⟩)⟩
    have r := placed F J P f ext t (by omega : 2*i.val+1 ≤ 2*l) x (P.right b)
    have s := placed F J P f ext t (by omega : 2*i.val+1+1 ≤ 2*l) (x.1,plus J x.2 b) (P.right b)
    exact ⟨_,_,r.1,s.1,r.2,s.2,g _ (by omega) _ _ _ (by
      rw [goes,ite_eq_right (show (2*i.val+1)%2≠0 by omega)];exact ⟨b,rfl,rfl⟩)⟩
  obtain ⟨a,b,u,v,r,s,k,m⟩ := z
  unfold wire
  split
  · rw [r,u,v];unfold curve;omega
  split
  · change curve t _ _ (j-1+1)=_
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)]
  rw [s,u,v];unfold curve;omega

include ext in
theorem gradient (g : Room F J P f t) (ht : 0<t) {E : Local F J V}
    (loc : ∀ i, 0 < i → i<2*l → ∀ x u v, E i x u v → near (f i x u) (f i x v))
    {x y} (e : graph F J P t E x y) : fill F J P f t y ≤ fill F J P f t x + 1 := by
  have p {x y} (e : Piece F J P t E x y) : near (fill F J P f t x) (fill F J P f t y) := by
    cases e with
    | inner u v a =>
      rw [(placed F J P f ext t v.le _ _).2,(placed F J P f ext t v.le _ _).2]
      exact loc _ u v _ _ _ a
    | part h =>
      rw [link F J P f ext g ht _ h.le,link F J P f ext g ht _ h]
      unfold near curve;omega
  exact e.elim (fun w => (p w).2) (fun w => (p w).1)
end Tower
end
