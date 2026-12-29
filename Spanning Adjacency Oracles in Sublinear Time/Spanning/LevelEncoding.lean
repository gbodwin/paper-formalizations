import Spanning.LevelEncode
import Spanning.LevelNumerical

namespace Spanning.Levels
open Finset
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [FloorSemiring K] {ρ r : K} {n k A B : ℕ}

def Encodes (ρ : K) (n A B : ℕ) :=
  0 < B ∧ B ≤ A ∧ A ≤ 200*n^2 ∧
  ∀ d ≤ n, ratioCount A B (Nat.clog 2 n*100) d =
    ⌈(2*d*(Nat.clog 2 n*100:ℕ) : K)/ρ⌉₊

theorem encoding_exists (hn : 2 ≤ n) (hp : 1 ≤ ρ) :
    ∃ A B, Encodes ρ n A B := by
  obtain ⟨A,B,p,s,l,q⟩ := encode_ceilings (N := 200*n^2) (by
    have : 0 < n := by omega
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)) hp
  refine ⟨A,B,p,s,l,fun d hd => ?_⟩
  have c : Nat.clog 2 n ≤ n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have x : 2*d*(Nat.clog 2 n*100) ≤ 200*n^2 := by
    apply (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hd) (Nat.mul_le_mul_right _ c)).trans_eq
    ring
  have u := q _ x
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at u
  exact u

omit [IsStrictOrderedRing K] in
theorem encoded_rows (a : Encodes ρ n A B) (I : Input n) :
    amount I ρ (Nat.clog 2 n*100) = counts I (Nat.clog 2 n*100) A B :=
  funext fun v => (a.2.2.2 _ (I.degree_small v).le).symm

open Classical in
theorem encoded_input (a : Encodes ρ n A B) (I : Input n) (hn : 2 ≤ n) (le : k+1 ≤ n)
    (h : 1 ≤ r) (e : r^(k+1) = n) (hp : 1 ≤ ρ) :
    let j := Nat.clog 2 n*100
    let m := counts I j A B
    n^93*(univ.filter fun x : Toss I k j m =>
      ¬∀ u, Result I k j r ρ (numerical I k j A B x u)).card ≤
      Fintype.card (Toss I k j m) := by
  intro j m
  have g := theorem_6_3 I hn le h e hp
  dsimp only at g
  rw [encoded_rows a I] at g
  apply le_trans _ g
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro x hx
  obtain ⟨mem,bad⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem,fun b => bad fun u =>
    result_of_complete I h e (bit_width n) x u (b u)⟩

end Spanning.Levels
