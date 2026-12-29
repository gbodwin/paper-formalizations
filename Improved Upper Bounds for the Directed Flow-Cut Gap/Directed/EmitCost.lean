import Directed.PathCost
import Directed.EmitCached
namespace Directed.Emit
open Poly Maker Height Finset Program
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    (U : Finset V) (b : V) {n e k : ℕ} (ix : V ≃ Fin n) (p : Packet V n e)

def maskWork (S : Finset V) :=
  let d := fun T => Cost.comparisons G T (fun _ => 0) b
  d S + ∑ j : V, d (S.erase j)

def schedule :=
  Cost.comparisons G U (readX p) b + ∑ i, maskWork G b (payload ix (p.2 i).1)

theorem mask_bound (S : Finset V) :
    maskWork G b S ≤ (Fintype.card V+1)*Fintype.card V^3 := by
  unfold maskWork
  dsimp only
  rw [Nat.succ_mul,Nat.add_comm (Fintype.card V * _)]
  apply Nat.add_le_add (Cost.comparisons_le ..)
  exact (sum_le_sum fun i _ => Cost.comparisons_le G (S.erase i) (fun _ => 0) b).trans_eq
    (by rw [sum_const,card_univ,smul_eq_mul])

theorem schedule_bound :
    schedule G U b ix p ≤ (1+n*(n+1))*n^3 := by
  have c := Fintype.card_congr ix
  rw [Fintype.card_fin] at c
  unfold schedule
  apply (Nat.add_le_add (Cost.comparisons_le ..)
    (sum_le_sum fun i _ => mask_bound G b (payload ix (p.2 i).1))).trans_eq
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,c]
  ring

theorem fraction_small (v : Fraction e) : Small (e+2) (readQ v) := by
  unfold readQ
  by_cases h : v.2.val = 0
  · rw [h,Nat.cast_zero,div_zero]; exact zero _
  have t : v.1.val ≤ 2^(e+2) := v.1.isLt.le
  have d : v.2.val ≤ 2^(e+2) := v.2.isLt.le
  rw [div_eq_mul_inv]
  unfold Small
  rw [Rat.num_mul,Rat.den_mul]
  refine ⟨(Int.natAbs_ediv_le_natAbs ..).trans ?_,(Nat.div_le_self ..).trans ?_⟩
  · simp only [Int.natAbs_mul,Rat.num_natCast,Rat.num_inv,Rat.den_natCast,Int.natAbs_natCast,
      Int.natAbs_sign,mul_one]
    split <;> simp
  simp only [Rat.den_natCast,Rat.den_inv,one_mul]
  split
  · exact Nat.one_le_pow _ _ (by decide)
  rw [Rat.num_natCast,Int.natAbs_natCast]
  exact d

omit [Fintype V] [LinearOrder V] in
theorem walk_small {u : V → ℚ} (s : ∀ j, Small k (u j)) (t : List V) :
    Small (t.length*(k+1)) (len u t) := by
  induction t with
  | nil => simp only [len,List.map_nil,List.sum_nil]; exact zero _
  | cons j t ih =>
    rw [List.length_cons,Nat.succ_mul]
    change Small _ (u j + len u t)
    exact ((s j).add ih).mono (by omega)

theorem candidates_small {u : V → ℚ} (s : ∀ j, Small k (u j)) {r : ℕ}
    (h : r < Fintype.card V) (a : V) (t : List V)
    (ht : t ∈ choices G U b (dp G U u b r) a) :
    Small (Fintype.card V*(k+1)) (len u t) := by
  have z := (Cost.candidates G U u a b r).2 t ht
  exact (walk_small s t).mono (Nat.mul_le_mul_right _ (z.trans h))
end Directed.Emit
