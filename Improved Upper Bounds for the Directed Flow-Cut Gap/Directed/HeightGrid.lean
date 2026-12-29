import Directed.HeightDual
namespace Directed.Height
open Finset Maker LP

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [LinearOrder J]
  {A : I → J → ℚ} {b : I → ℚ} {d u : J → ℚ} {v : I → ℚ} {k n : ℕ}

/-- Zero represents a skipped search or a success on grid zero. -/
def stop (A : I → J → ℚ) (b : I → ℚ) (d u : J → ℚ) (v : I → ℚ) :=
  if h : Primal A b u ∧ Dual A d v then Nat.find (terminates h.1 h.2) else 0

theorem stop_le (h : DataBound A b d k) (hn : Fintype.card I + Fintype.card J ≤ n)
    (u : J → ℚ) (v : I → ℚ) : stop A b d u v ≤ 2^allowance n k := by
  unfold stop
  split
  next e =>
    obtain ⟨x,y,p,q,eq,a,c⟩ := bounded_duality e.1 e.2 h hn
    exact (search_height e.1 e.2 p q eq).trans (max_le a c)
  exact Nat.zero_le _

theorem grid_small {q : ℚ} {s t : ℕ} (h : q ∈ Rational.grid s) (e : s ≤ 2^t) :
    Small (t+1) q := by
  obtain ⟨i,hi,ha⟩ := mem_biUnion.mp h
  obtain ⟨j,hj,eq⟩ := mem_image.mp ha
  have a := mem_range.mp hi
  have c := mem_range.mp hj
  rw [← eq,div_eq_mul_inv]
  unfold Small
  rw [Rat.num_mul,Rat.den_mul,pow_succ]
  refine ⟨(Int.natAbs_ediv_le_natAbs ..).trans ?_,(Nat.div_le_self ..).trans ?_⟩
  · simp only [Int.natAbs_mul,Rat.num_natCast,Rat.num_inv,Rat.den_natCast,Int.natAbs_natCast,
      Int.natAbs_sign,mul_one]
    have : 0 < 2^t := by positivity
    split <;> simp; omega
  simp only [Rat.den_natCast,Rat.den_inv,one_mul]
  have : 0 < 2^t := by positivity
  split
  · omega
  rw [Rat.num_natCast,Int.natAbs_natCast]; omega

theorem solve_le (h : DataBound A b d k) (hn : Fintype.card I + Fintype.card J ≤ n)
    {t : ℕ} (ht : allowance n k + 1 ≤ t) (hu : ∀ j, Small t (u j)) (v : I → ℚ) :
    ∀ j, Small t (Maker.solve A b d u v j) := by
  intro j
  have e := stop_le h hn u v
  unfold Maker.solve
  split
  next ok =>
    rw [stop,dite_eq_left ok] at e
    have mem := (mem_filter.mp (selected _ (Nat.find_spec (terminates ok.1 ok.2)))).1
    exact (grid_small (Fintype.mem_piFinset.mp mem j) e).mono ht
  exact hu j

end Directed.Height
