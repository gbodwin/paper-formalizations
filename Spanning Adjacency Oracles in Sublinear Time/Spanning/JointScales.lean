import Spanning.UnionBound

namespace Spanning.Multi
open Finset Color
variable {I : Type} [Fintype I] [DecidableEq I]
  {n δ r j : ℕ} {G : Graph (Vertex n)} {m : Mode} {ell : I → ℕ}

def result (G : Graph (Vertex n)) (m : Mode) (ell : I → ℕ) (δ r j : ℕ)
    (u : I → Choices n) :=
  let H := output G m ell δ r j u
  Spanner G H m.stretch ∧ r*power m δ*H.card ≤ totalBudget m n δ r j (Fintype.card I)

open Classical in
noncomputable def failures (G : Graph (Vertex n)) (m : Mode) (ell : I → ℕ) (δ r j : ℕ) :=
  (productSpace G ell r j).filter fun u => ¬result G m ell δ r j u

theorem joint_scales (s : Simple G) (cut : Cutoff G m δ) (cover : Covers G ell δ)
    (pos : ∀ i, 0 < ell i) (jp : 0 < j)
    (le : ∀ i, ell i ≤ n) (lo : ∀ i, δ ≤ 2*ell i) (r : ℕ) :
    2^j * (failures G m ell δ r j).card ≤
      Fintype.card I * ((n+1+n^2)*(productSpace G ell r j).card) := by
  classical
  apply le_trans _ (family_tail G m pos jp r)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro u hu
  obtain ⟨leg,no⟩ := mem_filter.mp hu
  by_contra ok
  exact no ⟨all_paths cover leg ok,total_size s cut jp le lo leg ok⟩

theorem high_confidence {E F q : ℕ} (hn : 2 ≤ n) (le : q ≤ Nat.clog 2 n+1)
    (bound : 2^(100*Nat.clog 2 n)*F ≤ q*((n+1+n^2)*E)) :
    n^95 * F ≤ E := by
  have l : Nat.clog 2 n ≤ n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have a : q ≤ n^2 := by nlinarith
  have b : n+1+n^2 ≤ n^3 := by
    have x : n+1 ≤ n^2 := by nlinarith
    have y := Nat.mul_le_mul_right (n^2) hn
    linarith
  have c : n^100 ≤ 2^(100*Nat.clog 2 n) := by
    rw [Nat.mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n^5 from pow_pos (by omega) _)
  calc
    _ = n^100 * F := by ring
    _ ≤ q*((n+1+n^2)*E) := (Nat.mul_le_mul_right _ c).trans bound
    _ ≤ n^2*(n^3*E) := Nat.mul_le_mul a (Nat.mul_le_mul_right _ b)
    _ = _ := by ring

end Spanning.Multi
