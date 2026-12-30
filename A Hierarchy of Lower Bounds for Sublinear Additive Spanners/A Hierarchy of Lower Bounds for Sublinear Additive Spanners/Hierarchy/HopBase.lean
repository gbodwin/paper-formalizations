import Hierarchy.Frame
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card

/-! §4. A trek is an undirected walk in a layered weighted graph.
The index records only backwards weight. Total length is the change
in height plus twice this index. -/
set_option autoImplicit false
namespace Hierarchy.Hop
variable {P Q V : Type} {d a r c : ℕ}

inductive Trek (E : V → V → Prop) (h : V → ℕ) : V → V → ℕ → Prop where
  | nil (x) : Trek E h x x 0
  | up {x y} : E x y → Trek E h x y 0
  | down {x y} : E x y → Trek E h y x (h y - h x)
  | join {x y z i j} : Trek E h x y i → Trek E h y z j → Trek E h x z (i+j)

variable {E : V → V → Prop} {h : V → ℕ} {x y : V} {n : ℕ}

theorem Trek.reverse (w : Trek E h x y n) (bd : ∀ x, h x ≤ d) :
    Trek (fun x y => E y x) (fun x => d-h x) y x n := by
  induction w with
  | nil => exact .nil _
  | up e => exact .up e
  | @down x y e =>
    rw [show h y - h x = d-h x-(d-h y) by have := bd x; have := bd y; omega]
    exact .down e
  | join _ _ ih jh => rw [Nat.add_comm]; exact .join jh ih

def cheap (r c : ℕ) (g : Q → V → ℕ) (q : Q) (x y : V) (n : ℕ) :=
  g q y ≤ g q x + r*n + c

def covered (r c : ℕ) (g : Q → V → ℕ) (x y : V) (n : ℕ) :=
  ∃ A : Finset Q, A.card ≤ c ∧ ∀ q, q ∉ A → cheap r c g q x y n

theorem allCheap {g : Q → V → ℕ} (a : ∀ q, cheap r c g q x y n) : covered r c g x y n :=
  ⟨∅, by simp, fun q _ => a q⟩

structure Net (P Q V : Type) (d a r c : ℕ) where
  port : Bool → P → V
  ask : Q → Bool → P
  inject : Function.Injective ask
  edge : V → V → Prop
  level : V → ℕ
  bonus : Q → V → ℕ
  bounded : ∀ x, level x ≤ d
  ends : ∀ b x, level (port b x) = if b then d else 0
  rises : ∀ x y, edge x y → level x < level y
  route : ∀ q, ∃ m, Walk edge (port false (ask q false)) (port true (ask q true)) m
  cap : ∀ q x, bonus q x ≤ a
  atEnds : ∀ q b, bonus q (port b (ask q b)) = if b then a else 0
  unit : ∀ q x y, edge x y → bonus q y ≤ bonus q x + 1 ∧
    bonus q x ≤ bonus q y + r*(level y - level x) + 1
  pack : ∀ x y n, Trek edge level x y n → covered r c bonus x y n

namespace Net
variable (B : Net P Q V d a r c)

def reverse : Net P Q V d a r c where
  port b := B.port (!b)
  ask q b := B.ask q (!b)
  inject := by
    intro p q e
    apply B.inject
    funext b
    simpa using congrFun e (!b)
  edge x y := B.edge y x
  level x := d - B.level x
  bonus q x := a - B.bonus q x
  bounded _ := Nat.sub_le _ _
  ends b x := by cases b <;> simp [B.ends]
  rises x y e := by have := B.bounded x; have := B.rises _ _ e; omega
  route q := by obtain ⟨m,w⟩ := B.route q; exact ⟨m,w.rev⟩
  cap _ _ := Nat.sub_le _ _
  atEnds q b := by cases b <;> simp [B.atEnds]
  unit q x y e := by
    have he : d-B.level y-(d-B.level x) = B.level x-B.level y := by
      have := B.bounded x; have := B.bounded y; omega
    rw [he]
    have := B.unit q _ _ e
    omega
  pack x y n w := by
    have wt := w.reverse (d := d) (fun x => Nat.sub_le _ _)
    have he : (fun x => d - (d - B.level x)) = B.level :=
      funext fun x => Nat.sub_sub_self (B.bounded x)
    change Trek B.edge (fun x => d - (d - B.level x)) y x n at wt
    rw [he] at wt
    obtain ⟨A,hA,h⟩ := B.pack _ _ _ wt
    refine ⟨A,hA,fun q hq => ?_⟩
    have := h q hq
    dsimp only [cheap] at this ⊢
    omega

def orient (i : ℕ) := if side i then B else B.reverse

theorem exit (i : ℕ) (q : Q) : (B.orient i).ask q true = B.ask q (side i) := by
  unfold orient
  cases side i <;> rfl

theorem enter (i : ℕ) (q : Q) : (B.orient (i+1)).ask q false = B.ask q (side i) := by
  unfold orient
  rw [side_next]; cases side i <;> rfl
end Net
end Hierarchy.Hop
