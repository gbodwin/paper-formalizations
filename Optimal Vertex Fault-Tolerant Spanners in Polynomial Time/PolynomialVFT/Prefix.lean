import PolynomialVFT.Cap
noncomputable section
namespace PolynomialVFT
open SimpleGraph Finset VFTSpanners
open scoped ENNReal
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V]


/-- A cumulative bound for every valid history suffices. The external
implementation need not come equipped with an amortization potential. -/
structure Incremental (V : Type) [DecidableEq V] where
  State : Type
  C : ℕ
  pos : 0 < C
  init : Finset (Node V) → State
  push : State → Arc V → State
  ask : State → Node V → Node V → Bool
  cost : State → ℕ
  good : State → Finset (Node V) → Finset (Arc V) → ℕ → Prop
  empty : ∀ U, good (init U) U ∅ 0
  step : ∀ z U A m a, good z U A m → a ∈ U ×ˢ U →
    good (push z a) U (insert a A) (m+1) ∧ cost z ≤ cost (push z a)
  read : ∀ z U A m x y, good z U A m → x ∈ U → y ∈ U →
    (ask z x y = true ↔ connected A x y)
  bound : ∀ z U A m, good z U A m → cost z ≤ C*(U.card^2+U.card*m)

namespace Incremental
variable (b : Incremental V)

abbrev Tracked := b.State × ℕ × ℕ
def paid (s : b.Tracked) := (b.cost s.1+b.C-1)/b.C
def reserve (s : b.Tracked) := s.2.1^2 + s.2.1*s.2.2 - b.paid s
def valid (s : b.Tracked) (U : Finset (Node V)) (A : Finset (Arc V)) :=
  s.2.1 = U.card ∧ b.good s.1 U A s.2.2

theorem raw_le (s : b.Tracked) : b.cost s.1 ≤ b.C*b.paid s := by
  have ht := Nat.lt_mul_div_succ (b.cost s.1+b.C-1) b.pos
  rw [mul_add,mul_one] at ht
  unfold paid
  omega

theorem telescoping (s : b.Tracked) (U : Finset (Node V)) (A : Finset (Arc V))
    (hs : b.valid s U A) :
    b.paid s + b.reserve s = U.card^2 + U.card*s.2.2 := by
  have hh := b.bound _ _ _ _ hs.2
  have hi : b.paid s ≤ U.card^2+U.card*s.2.2 := by
    apply (Nat.div_le_iff_le_mul b.pos).mpr
    rw [mul_comm _ b.C]
    omega
  unfold reserve
  rw [hs.1,Nat.add_sub_of_le hi]

def oracle : Oracle V where
  State := b.Tracked
  init U := (b.init U,U.card,0)
  push s a := (b.push s.1 a,s.2.1,s.2.2+1)
  ask s := b.ask s.1
  valid := b.valid
  paid := b.paid
  bank := b.reserve
  initial U := by
    have hv : b.valid (b.init U,U.card,0) U ∅ := ⟨rfl,b.empty U⟩
    exact ⟨hv,by rw [b.telescoping _ _ _ hv]; simp⟩
  insertion s U A a hs ha := by
    obtain ⟨hv,hm⟩ := b.step _ _ _ _ _ hs.2 ha
    have hnew : b.valid (b.push s.1 a,s.2.1,s.2.2+1) U (insert a A) := ⟨hs.1,hv⟩
    refine ⟨hnew,?_,?_⟩
    · unfold paid
      exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right hm _) _)
    · rw [b.telescoping _ _ _ hs,b.telescoping _ _ _ hnew]
      simp [mul_add,add_assoc]
  answer s U A x y hs := b.read _ _ _ _ x y hs.2

variable [Fintype V] {I : Type} [Fintype I] (S : I → Finset V)

/-- Actual recorded data structure costs plus C units per query, comparison
and unit of preparation, retaining the supplied implementation constant. -/
def invoice (G : SimpleGraph V) (w : Sym2 V → ℝ) (k d prep : ℕ) :=
  let z := b.oracle.simulate S (2*k-1) d (greedyInput G w)
  b.C*(prep + ∑ e ∈ G.edgeFinset, Oracle.scans S e) + ∑ i, b.cost (z.2 i).1

theorem refinement (G : SimpleGraph V) (w : Sym2 V → ℝ) (k d prep : ℕ) (hk : 1 ≤ k) :
    b.oracle.result S G w k d = output G w (fast S (2*k-1) d) ∧
    b.invoice S G w k d prep ≤ b.C*work G (output G w (fast S (2*k-1) d)) k prep S := by
  obtain ⟨h1,h2⟩ := b.oracle.refinement S G w k d prep hk
  refine ⟨h1,le_trans ?_ (Nat.mul_le_mul_left _ h2)⟩
  unfold invoice Oracle.invoice
  dsimp only
  conv => rhs; rw [mul_add,mul_sum]
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro i _
  exact b.raw_le ((b.oracle.simulate S (2*k-1) d (greedyInput G w)).2 i)
end Incremental
end PolynomialVFT
