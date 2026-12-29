import PathDiscrepancy.LadderRate
import PathDiscrepancy.FiniteDrawings
import PathDiscrepancy.GraphTrials

/-! Theorem 1.1. For any prescribed factor, at unbounded sizes the
linear family beats every undirected unique shortest-path table. -/
namespace PathDiscrepancy.Separation
open Ordered Finset

def columns (s : ℕ) := 2^(2*(2*s)+6)
def blockSize (s : ℕ) := 16*2^(2*s)
def bits (s : ℕ) := 8*s+20

theorem parameters (s : ℕ) :
    3*columns s ≤ blockSize s * blockSize s ∧ 2*(3*columns s)^2 < 2^(bits s) := by
  have eq : columns s = 64*(2^(2*s))^2 := by
    unfold columns
    rw [pow_add,show 2*(2*s) = (2*s)*2 by omega,pow_mul]
    ring
  rw [eq,blockSize,bits,pow_add,show 8*s = 2*s*4 by omega,pow_mul 2 (2*s) 4]
  constructor
  · calc
      _ = 192*(2^(2*s))^2 := by ring
      _ ≤ 256*(2^(2*s))^2 := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by ring
  calc
    _ = (2^(2*s))^4 * 73728 := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left (by decide) (Nat.pow_pos (Nat.two_pow_pos _))

theorem factor {s M : ℕ} (big : 3584*M^2 ≤ s) :
    M^2 * (8 * blockSize s * bits s) < (2^(2*s))^2 := by
  have high : 3584*M^2 < 2^s := big.trans_lt Nat.lt_two_pow_self
  have k : bits s ≤ 28 * 2^s := by
    have low : s < 2^s := Nat.lt_two_pow_self
    unfold bits; omega
  have one : 128*M^2*bits s < 2^(2*s) := by
    calc
      _ ≤ 128*M^2*(28*2^s) := Nat.mul_le_mul_left _ k
      _ = (3584*M^2)*2^s := by ring
      _ < 2^s*2^s := Nat.mul_lt_mul_of_pos_right high (Nat.two_pow_pos _)
      _ = _ := by rw [two_mul,pow_add]
  unfold blockSize
  exact lt_of_eq_of_lt (by ring : M^2*(8*(16*2^(2*s))*bits s) = 128*M^2*bits s * 2^(2*s))
    ((Nat.mul_lt_mul_of_pos_right one (Nat.two_pow_pos _)).trans_eq (pow_two _).symm)

open Ladder
theorem separate (M m : ℕ) :
    ∃ s ≥ m, ∃ F : Finset (Finset ℕ),
      (family (columns s) F).card ≤ 2*(columns s+1) ∧
      M^2 * (8 * blockSize s * bits s) < (2^(2*s))^2 ∧
      ∀ c : Sym2 Ladder.V → Bool, ∃ p ∈ family (columns s) F,
        p.Nodup ∧ p.IsChain grid ∧ p.toFinset ⊆ verts (columns s) ∧
        (Edges.edges p).IsChain line ∧ (Edges.edges p).Nodup ∧
        Edges.row p ⊆ keys (columns s) ∧ (2:ℤ)^(2*s) ≤ |∑ e ∈ Edges.row p, sign (c e)| := by
  let s := max m (3584*M^2)
  obtain ⟨F,_,card,hard⟩ := Ladder.linear (2*s)
  refine ⟨s,le_max_left _ _,F,card,factor (le_max_right _ _),?_⟩
  intro c
  obtain ⟨p,hp,walk,nd,low⟩ := hard c
  exact ⟨p,hp,(valid hp).1,(valid hp).2.1,(support hp).1,walk,nd,(support hp).2,low⟩

universe u
theorem unique_bound {X : Type u} [DecidableEq X] {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (tail : SignTail.{u}) {a : X → X → Prop} {w : X → X → R}
    (sym : ∀ u v, a u v → a v u) (ws : ∀ u v, w u v = w v u)
    {P : Finset (List X)} (paths : ∀ p ∈ P, Geodesic a w p)
    (U : Finset X) (sub : ∀ p ∈ P, p.toFinset ⊆ U) {s : ℕ}
    (size : U.card ≤ 3*columns s) (count : P.card ≤ U.card^2) :
    (∀ Y ⊆ U, ∃ c : X → Bool, ∀ p ∈ P,
      (linearAnswer Y p.toFinset c).natAbs^2 ≤ 4*blockSize s*bits s) ∧
    (∀ Y ⊆ Edges.ground P, ∃ c : Sym2 X → Bool, ∀ p ∈ P,
      (linearAnswer Y (Edges.row p) c).natAbs^2 ≤ 8*blockSize s*bits s) :=
  undirected_graph tail sym ws paths U sub _ _ (Nat.mul_pos (by decide) (Nat.two_pow_pos _))
    (size.trans (parameters s).1) ((Nat.mul_le_mul_left 2
      (count.trans (Nat.pow_le_pow_left size 2))).trans_lt (parameters s).2)

end PathDiscrepancy.Separation
