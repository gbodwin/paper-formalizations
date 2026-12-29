import Spanning.LevelAmount
import Spanning.Interface

namespace Spanning.Levels
open Finset
variable {n : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [FloorSemiring K] {ρ : K}

theorem handshake (I : Input n) : ∑ v, I.degree v = 2*I.graph.card := by
  have point (v : Vertex n) : I.degree v = ∑ e ∈ I.graph,
      if v = e.1 ∨ v = e.2 then 1 else 0 := by
    rw [← I.valence_eq]
    simp [Sampling.valence]
  simp only [point]
  rw [sum_comm]
  have each (e : Edge n) (g : e ∈ I.graph) :
      (∑ v, if v = e.1 ∨ v = e.2 then 1 else 0 : ℕ) = 2 := by
    have pair : (univ.filter fun v => v = e.1 ∨ v = e.2) = {e.1,e.2} := by ext; simp
    rw [← sum_filter,pair]
    simp [(I.simple e g).ne]
  rw [sum_congr rfl each,sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm]

def slots (I : Input n) (ρ : K) (j : ℕ) :=
  ∑ v, min (amount I ρ j v) (I.degree v)

theorem slot_budget (I : Input n) (hp : 1 ≤ ρ) (j : ℕ) :
    (slots I ρ j : K) ≤ n+4*j*I.graph.card/ρ := by
  have pos := zero_lt_one.trans_le hp
  have one (v : Vertex n) :
      ((min (amount I ρ j v) (I.degree v) : ℕ) : K) ≤ 1 + (2*j/ρ)*I.degree v := by
    apply (Nat.cast_le.mpr (min_le_left ..)).trans
    apply (Nat.ceil_lt_add_one (div_nonneg (by positivity : (0:K) ≤ 2*I.degree v*j) pos.le)).le.trans
    exact le_of_eq (by ring)
  have t : ∑ v, (I.degree v : K) = 2*I.graph.card := by exact_mod_cast handshake I
  rw [slots,Nat.cast_sum]
  apply (sum_le_sum fun v _ => one v).trans
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,← mul_sum,t]
  exact le_of_eq (by ring)

end Spanning.Levels
