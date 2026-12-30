import Hierarchy.HopBase
import Hierarchy.Packing

/-! Weighted undirected inputs. Store each edge once, oriented uphill.
The weight is the positive height difference. A hop between arbitrary
vertices has exactly the length of a shortest input walk. -/
set_option autoImplicit false
namespace Hierarchy.Hop
variable {V W : Type} {x y z : V} {n m : ℕ}

structure Weighted (V : Type) where
  edge : V → V → Prop
  level : V → ℕ
  up : ∀ x y, edge x y → level x < level y

namespace Weighted
variable (G : Weighted V)

abbrev Path := Trek G.edge G.level

def cost (x y : V) (n : ℕ) : ℤ := (G.level y : ℤ) - G.level x + 2*n

theorem nonnegative (p : G.Path x y n) : 0 ≤ G.cost x y n := by
  unfold cost
  induction p with
  | nil => omega
  | up e => have := G.up _ _ e; omega
  | down e => have := G.up _ _ e; omega
  | join _ _ ih jh => omega

theorem edge_weight (e : G.edge x y) :
    G.cost x y 0 = G.level y - (G.level x : ℤ) ∧
    G.cost y x (G.level y-G.level x) = G.level y - (G.level x : ℤ) ∧
    0 < G.level y - (G.level x : ℤ) := by
  have := G.up _ _ e
  unfold cost
  omega

theorem add_cost (x y z : V) (n m : ℕ) :
    G.cost x z (n+m) = G.cost x y n + G.cost y z m := by unfold cost; omega

def Shortest (x y : V) (n : ℕ) :=
  G.Path x y n ∧ ∀ m, G.Path x y m → G.cost x y n ≤ G.cost x y m

theorem unique {G : Weighted V} (a : G.Shortest x y m) (b : G.Shortest x y n) : m = n := by
  have := a.2 _ b.1
  have := b.2 _ a.1
  unfold cost at *
  omega

theorem exists_min (p : G.Path x y n) : ∃ i, G.Shortest x y i := by
  classical
  have h : ∃ i, G.Path x y i := ⟨n,p⟩
  refine ⟨_, Nat.find_spec h, ?_⟩
  intro j w
  have := Nat.find_min' h w
  unfold cost; omega

inductive Hops (G : Weighted V) (H : Finset (V × V)) : V → V → ℕ → ℕ → Prop where
  | nil (x : V) : Hops G H x x 0 0
  | up {x y : V} : G.edge x y → Hops G H x y 0 1
  | down {x y : V} : G.edge x y → Hops G H y x (G.level y - G.level x) 1
  | hop {x y : V} {n : ℕ} : arc H x y → G.Shortest x y n → Hops G H x y n 1
  | join {x y z : V} {i j a b : ℕ} : Hops G H x y i a → Hops G H y z j b → Hops G H x z (i+j) (a+b)

theorem expand {H : Finset (V × V)} (p : G.Hops H x y n m) : G.Path x y n := by
  induction p with
  | nil => exact .nil _
  | up e => exact .up e
  | down e => exact .down e
  | hop _ e => exact e.1
  | join _ _ ih jh => exact .join ih jh

def Hopset (H : Finset (V × V)) (β : ℕ) (ε : ℝ) :=
  ∀ x y n, G.Shortest x y n → ∃ j m, G.Hops H x y j m ∧ m ≤ β ∧
    (G.cost x y j : ℝ) ≤ (1+ε)*(G.cost x y n : ℝ)

end Weighted

namespace Net
variable {P Q : Type} {d t r c : ℕ} (B : Net P Q V d t r c)

def weighted : Weighted V := ⟨B.edge,B.level,B.rises⟩
def terminal (q : Q) (b : Bool) := B.port b (B.ask q b)

theorem direct (q : Q) : B.weighted.Shortest (B.terminal q false) (B.terminal q true) 0 := by
  constructor
  · obtain ⟨_,w⟩ := B.route q
    have h : ∀ a b l, Walk B.edge a b l → B.weighted.Path a b 0 := by
      intro a b l g
      induction g with
      | nil => exact .nil _
      | step e => exact .up e
      | join _ _ ih jh => exact .join ih jh
    exact h _ _ _ w
  · intro m _
    unfold Weighted.cost
    omega

theorem exclusions (x y : V) :
    ∃ A : Finset Q, A.card ≤ c ∧ ∀ q, q ∉ A → ∀ n, B.weighted.Shortest x y n →
      cheap r c B.bonus q x y n := by
  by_cases h : ∃ n, B.weighted.Shortest x y n
  · obtain ⟨n,hn⟩ := h
    obtain ⟨A,ha,g⟩ := B.pack x y n hn.1
    refine ⟨A,ha,fun q hq m hm => ?_⟩
    rw [Weighted.unique hm hn]
    exact g q hq
  · exact ⟨∅,by simp,fun _ _ n hn => (h ⟨n,hn⟩).elim⟩

theorem untouched [Fintype Q] (H : Finset (V × V)) (small : H.card * (2*c) < Fintype.card Q) :
    ∃ q, ∀ x y, arc H x y → ∀ n, B.weighted.Shortest x y n → cheap r c B.bonus q x y n := by
  classical
  choose A ha g using B.exclusions
  let U := H.biUnion fun e => A e.1 e.2 ∪ A e.2 e.1
  have hU : U.card ≤ H.card * (2*c) := by
    apply Finset.card_biUnion_le_card_mul
    intro e _
    exact (Finset.card_union_le _ _).trans (by have := ha e.1 e.2; have := ha e.2 e.1; omega)
  obtain ⟨q,_,hq⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show U.card < Finset.univ.card by simpa using hU.trans_lt small)
  refine ⟨q,fun x y e => g x y q ?_⟩
  intro h
  apply hq
  rcases e with e|e
  · exact Finset.mem_biUnion.mpr ⟨(x,y),e,Finset.mem_union_left _ h⟩
  · exact Finset.mem_biUnion.mpr ⟨(y,x),e,Finset.mem_union_right _ h⟩

theorem budget (hc : 0 < c) {H : Finset (V × V)} (q : Q)
    (h : ∀ x y, arc H x y → ∀ n, B.weighted.Shortest x y n → cheap r c B.bonus q x y n)
    (w : B.weighted.Hops H x y n m) :
    B.bonus q y ≤ B.bonus q x + r*n + c*m := by
  induction w with
  | nil => simp
  | up e => have := (B.unit q _ _ e).1; simp; omega
  | down e => have := (B.unit q _ _ e).2; simp [weighted]; omega
  | hop e p => simpa [cheap] using h _ _ e _ p
  | join _ _ ih jh => rw [Nat.mul_add,Nat.mul_add c]; omega

theorem finite [Fintype Q] (hc : 0 < c) {H : Finset (V × V)} {β : ℕ} {ε : ℝ}
    (small : H.card * (2*c) < Fintype.card Q) (hop : B.weighted.Hopset H β ε) :
    2*(t : ℝ) ≤ r*ε*d + 2*c*β := by
  obtain ⟨q,h⟩ := B.untouched H small
  obtain ⟨n,m,w,l,e⟩ := hop _ _ _ (B.direct q)
  have hb := B.budget hc q h w
  simp only [terminal,B.atEnds,Bool.false_eq_true,↓reduceIte,zero_add] at hb
  have g : (t : ℝ) ≤ r*(n:ℝ)+c*(β:ℝ) := by
    exact_mod_cast hb.trans (Nat.add_le_add_left (Nat.mul_le_mul_left c l) _)
  simp [Weighted.cost,weighted,terminal,B.ends] at e
  linarith [mul_le_mul_of_nonneg_left e (show 0 ≤ (r:ℝ) by positivity)]
end Net
end Hierarchy.Hop
