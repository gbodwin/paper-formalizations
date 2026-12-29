import GateController
namespace GraphRegularity.Gate
open Machine

theorem signRule (x y : ℤ) :
    answer (decide (x < 0)) (decide (y < 0)) (if decide (x < 0) then
      decide (y.natAbs ≤ x.natAbs) else decide (x.natAbs ≤ y.natAbs)) = decide (x ≤ y) := by
  by_cases h : x < 0 <;> by_cases k : y < 0 <;> simp [answer,h,k] <;> omega

theorem crosses (x y : ℚ) :
    answer (decide (x.num < 0)) (decide (y.num < 0)) (if decide (x.num < 0) then
      decide (y.num.natAbs*x.den ≤ x.num.natAbs*y.den) else
      decide (x.num.natAbs*y.den ≤ y.num.natAbs*x.den)) = decide (x ≤ y) := by
  have s := signRule (x.num*(y.den:ℤ)) (y.num*(x.den:ℤ))
  have fact (a b : ℚ) : a.num*(b.den:ℤ) < 0 ↔ a.num < 0 := by
    have h : (0:ℤ) < b.den := by exact_mod_cast b.den_pos
    exact ⟨fun z => lt_of_not_ge (fun p => z.not_ge (mul_nonneg p h.le)),
      fun z => mul_neg_of_neg_of_pos z h⟩
  simpa only [fact,Int.natAbs_mul,Int.natAbs_natCast,← Rat.le_iff] using s

variable {w : ℕ} {x y : ℚ}

theorem crossProduct (hx : Fits w (rep x)) (hy : Fits w (rep y)) :
    ∃ p : Tape, p.length = 3*w ∧ val p = x.num.natAbs*y.den ∧
      Trace mulStep (mulBudget w) (startMul (word w x).num (word w y).den) (.out p) := by
  obtain ⟨p,h,v,t⟩ := product (word w x).num (word w y).den w
    (by simp [word]) (by simp [word])
  have a : x.num.natAbs < 2^w := hx.1
  have b : y.den < 2^w := hy.2
  exact ⟨p,h,by simpa [word,exactBits a,exactBits b] using v,t⟩

theorem indexed (w : ℕ) (l : List ℚ) (i : ℕ) (hi : i < l.length) :
    Trace fetch (readCost w i) (beginRead i (table w l))
      (.out (table w l) (word w l[i])) := by
  have t := lookup w (l.take i) l[i] (l.drop (i+1))
  rw [List.length_take_of_le hi.le,List.getElem_cons_drop hi,List.take_append_drop] at t
  exact t
end GraphRegularity.Gate
