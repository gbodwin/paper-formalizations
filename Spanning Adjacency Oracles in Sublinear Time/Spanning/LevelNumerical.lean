import Spanning.LevelCompute
import Spanning.LevelComplete

namespace Spanning.Levels
open Finset
variable {n k j A B : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [FloorSemiring K] {r ρ : K}

def counts (I : Input n) (j A B : ℕ) := fun v => ratioCount A B j (I.degree v)

noncomputable def numerical (I : Input n) (k j A B : ℕ) (z : Toss I k j (counts I j A B))
    (u : Requests n) : Memory.CPU.Task (Option (Index n)) :=
  let t := computeThreshold n k j
  let g := machine I k j t.val (counts I j A B) z u
  ⟨g.val,g.steps+(t.steps+18*n+12*(j+1))⟩

def Result (I : Input n) (k j : ℕ) (r ρ : K) (g : Memory.CPU.Task (Option (Index n))) :=
  (g.steps:K) ≤ totalLimit I k j ρ + preparation n k j ∧
  ∃ q H, g.val = some q ∧ Serves I q H ∧ Spanner I.graph H (2*(k+1)-1) ∧
    (H.card:K) ≤ n*((k:K)+1+(48+24*j)*r*ρ^2)

theorem result_of_complete (I : Input n) (h : 1 ≤ r) (e : r^(k+1) = n)
    (wide : n ≤ 2^j) (z : Toss I k j (counts I j A B)) (u : Requests n)
    (good : Complete I k j r ρ
      (machine I k j (threshold (selection h) j) (counts I j A B) z u)) :
    Result I k j r ρ (numerical I k j A B z u) := by
  obtain ⟨val,time,_⟩ := compute_threshold wide h e
  simp only [Result,numerical,val,time,Nat.cast_add]
  refine ⟨?_,good.2⟩
  simpa only [Nat.cast_add] using add_le_add good.1
    (le_refl (preparation n k j:K))

open Classical in
theorem rational_input (I : Input n) (hn : 2 ≤ n) (le : k+1 ≤ n)
    (h : 1 ≤ r) (e : r^(k+1) = n) (bp : 0 < B) (ba : B ≤ A)
    (ratio : ρ = (A:K)/B) :
    let j := Nat.clog 2 n*100
    let m := counts I j A B
    n^93*(univ.filter fun x : Toss I k j m =>
      ¬∀ u, Result I k j r ρ (numerical I k j A B x u)).card ≤
      Fintype.card (Toss I k j m) := by
  intro j m
  have hp : 1 ≤ ρ := by
    rw [ratio,le_div_iff₀ (by exact_mod_cast bp : (0:K) < B),one_mul]
    exact_mod_cast ba
  have g := theorem_6_3 I hn le h e hp
  dsimp only at g
  have eq : amount I ρ (Nat.clog 2 n*100) = counts I (Nat.clog 2 n*100) A B :=
    (ratio_amount I bp ba ratio _).symm
  rw [eq] at g
  apply le_trans _ g
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro x hx
  obtain ⟨mem,bad⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem,fun a => bad fun u =>
    result_of_complete I h e (bit_width n) x u (a u)⟩

end Spanning.Levels
