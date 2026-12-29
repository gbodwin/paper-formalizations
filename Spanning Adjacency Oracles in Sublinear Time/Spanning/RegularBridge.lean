import Spanning.LevelBudget
import Spanning.Cuts

namespace Spanning.Lower
open Finset
variable {n d : ℕ}

theorem cut_sum (I : Input n) (c : Vertex n → Bool) :
    (∑ v, (c v).toNat * I.degree v) =
    2*(I.graph.filter fun e => c e.1 = true ∧ c e.2 = true).card +
    (cross I.graph c).card := by
  have point (v : Vertex n) : I.degree v = ∑ e ∈ I.graph,
      if v = e.1 ∨ v = e.2 then 1 else 0 := by
    rw [← I.valence_eq]
    simp [Sampling.valence]
  simp_rw [point,mul_sum]
  rw [sum_comm,cross,card_filter,card_filter,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro e he
  simp only [mul_ite,mul_one,mul_zero]
  have pair : (univ.filter fun v => v = e.1 ∨ v = e.2) = {e.1,e.2} := by ext; simp
  rw [← sum_filter,pair,sum_insert (by simp [(I.simple e he).ne]),sum_singleton]
  cases c e.1 <;> cases c e.2 <;> decide

theorem bridge_odd (I : Input n) (reg : ∀ v, I.degree v = d)
    (c : Vertex n → Bool) (one : (cross I.graph c).card = 1) : d%2 = 1 := by
  have e := cut_sum I c
  simp_rw [reg] at e
  rw [← sum_mul,one] at e
  by_contra ne
  have h : d%2 = 0 := by omega
  have g := congrArg (fun a : ℕ => a%2) e
  simp only [Nat.mul_mod _ d,h,mul_zero,Nat.zero_mod] at g
  omega

/-- The literal d² by d regular single-bridge block cannot occur. -/
theorem no_square_bridge (I : Input (d^2)) (reg : ∀ v, I.degree v = d)
    (c : Vertex (d^2) → Bool) : (cross I.graph c).card ≠ 1 := by
  intro one
  have odd := bridge_odd I reg c one
  have e := Levels.handshake I
  simp only [reg,sum_const,card_univ,Vertex,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,sq] at e
  have g := congrArg (fun a : ℕ => a%2) e
  have a : (d*d*d)%2 = 1 := by
    rw [Nat.mul_mod, Nat.mul_mod d d,odd]
  exact absurd (a.symm.trans g) (by omega)

end Spanning.Lower
