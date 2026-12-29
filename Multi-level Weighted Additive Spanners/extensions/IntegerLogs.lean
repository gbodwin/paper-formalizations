import SectionTwo
namespace MLWAS.Correction
open Finset Repair
open scoped Classical
noncomputable section
variable {V : Type} {x y : ℕ}

theorem bits_of (h : x < 2^y) (p : 1 ≤ y) : bits x ≤ y := by
  by_cases z : x = 0
  · simpa [bits,z] using p
  exact Nat.log_lt_of_lt_pow z h

theorem bp (x : ℕ) : 1 ≤ bits x := Nat.succ_pos _

theorem bm (x y : ℕ) : bits (x*y) ≤ bits x + bits y := by
  apply bits_of _ ((bp _).trans (Nat.le_add_right ..))
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (pow_bits _) (pow_bits _)

theorem bs (x : ℕ) : bits (x+1) ≤ bits x + 1 := by
  apply bits_of _ (Nat.succ_pos _)
  rw [pow_succ]
  have := pow_bits x
  omega

theorem bl (x : ℕ) : bits x ≤ x+1 := Nat.succ_le_succ (Nat.log_le_self ..)

theorem bt (x : ℕ) : bits (2*x) ≤ 2 + bits x := by
  simpa only [show bits 2 = 2 by decide] using bm 2 x

variable [Fintype V]
def budget (G : Graph V) := bits (Fintype.card V) + G.W

local instance : Fintype (Sym2 V) := Fintype.ofSurjective (fun p : V × V => s(p.1,p.2)) (by
  intro e; induction e using Sym2.ind with | _ a b => exact ⟨(a,b),rfl⟩)

theorem log_bounds (G : Graph V) :
    levels G ≤ 5*budget G ∧ hubBits V ≤ 2*budget G ∧ codeBits G ≤ 25*budget G := by
  let n := Fintype.card V
  let m := G.E.card
  let b := budget G
  have a : 1 ≤ b := (bp n).trans (Nat.le_add_right ..)
  have c : bits n ≤ b := Nat.le_add_right ..
  have d : G.W ≤ b := Nat.le_add_left ..
  have edges : Fintype.card (Sym2 V) ≤ n*n := by
    simpa only [Fintype.card_prod] using Fintype.card_le_of_surjective
      (fun r : V × V => s(r.1,r.2)) (by
        intro e; induction e using Sym2.ind with | _ u v => exact ⟨(u,v),rfl⟩)
  have s : m ≤ n*n := (card_le_univ G.E).trans edges
  have u : bits m ≤ bits (n*n) := Nat.succ_le_succ (Nat.log_mono_right s)
  have e : bits m ≤ 2*b := by have := bm n n; omega
  have l : levels G ≤ 5*b := by
    change bits (2*m+1) ≤ 5*b
    have := bt m
    have := bs (2*m)
    omega
  have v : bits (width G) ≤ 5*b := by
    unfold width
    have := bl G.W
    have := bt G.W
    have := bs (2*G.W)
    omega
  have f : bits (Fintype.card (Label G)) ≤ 13*b := by
    simp only [Label,Fintype.card_prod,Fintype.card_fin]
    change bits (n*(n*(width G*((m+1)*(m+1))))) ≤ 13*b
    apply (bm ..).trans
    apply (Nat.add_le_add c (bm ..)).trans
    apply (Nat.add_le_add_left (Nat.add_le_add c (bm ..)) _).trans
    have g : bits ((m+1)*(m+1)) ≤ 6*b := by have := bm (m+1) (m+1); have := bs m; omega
    omega
  refine ⟨l,show bits (n*n) ≤ 2*b by have := bm n n; omega,?_⟩
  unfold codeBits
  apply (bm ..).trans
  apply (Nat.add_le_add (bt _) (bt _)).trans
  have := bl (levels G)
  have := bs (Fintype.card (Label G))
  change _ ≤ 25*b
  omega

theorem overhead_bound (G : Graph V) (w : 1 ≤ G.W) :
    overhead G ≤ 990*G.W*(budget G)^2 := by
  obtain ⟨a,b,c⟩ := log_bounds G
  have e : width G ≤ 3*G.W := by unfold width; omega
  unfold overhead
  exact (Nat.mul_le_mul (Nat.mul_le_mul a e)
    (Nat.add_le_add (Nat.mul_le_mul_left 2 c) (Nat.mul_le_mul_left 8 b))).trans_eq (by ring)
end
end MLWAS.Correction
