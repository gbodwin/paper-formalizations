import CalibInstall
namespace GraphRegularity.Gate.Calib
open Machine Addr Occ.Word Cost
variable {n b : ℕ} {A : MatrixQ n} {C ε : ℚ}
theorem fits {x : ℚ} (h : Bits (bits n b) (x:ℝ)) : Fits (width n b) (rep x) :=
  fits_bits ((h.mono (Weak.roomInput n _)).mono (Weak.roomScore n _))
theorem atTwo [NeZero n] (d : Data n) : At (cells d) 2 (d.u 0) := by
  simpa using Addr.cell d (k:=0) (v:=d.u) rfl (0:Fin n)
theorem compareAt {i j : ℕ} {x y : ℚ} {d : Data n}
    (hi : At (cells d) i x) (hj : At (cells d) j y)
    (a : Bits (bits n b) (x:ℝ)) (c : Bits (bits n b) (y:ℝ)) :
    let w := width n b
    let m := memory w d
    Within Gate.step (elapsed w i j) (Gate.start m i j) (.done m (decide (x ≤ y))) := by
  obtain ⟨u,rfl⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨v,rfl⟩ := List.getElem?_eq_some_iff.mp hj
  exact .exactT (compareTable _ _ _ _ u v (fits a) (fits c))
theorem initial [NeZero n] (A : MatrixQ n) (ε : ℚ) (hc : Bits b (C:ℝ)) :
    let w := width n b
    let m := memory w (input A C ε)
    Within Gate.step (elapsed w 1 2) (Gate.start m 1 2) (.done m (decide (1 ≤ C))) :=
  compareAt rfl (atTwo (input A C ε)) WL.oneBit (hc.mono (larger n b))
theorem finalTest [NeZero n] (h : WL.Sized b A) (hc : Bits b (C:ℝ)) (he : Bits b (ε:ℝ)) :
    let w := width n b
    let m := memory w (seed A (delta A C ε))
    Within Gate.step (elapsed w 2 0) (Gate.start m 2 0) (.done m (decide (η A C ε ≤ 0))) := by
  have u : delta A C ε ≤ 0 ↔ η A C ε ≤ 0 := by
    rw [delta,div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n) : (0:ℚ) < n),zero_mul]
  simp only [← u]
  exact compareAt (atTwo (seed A (delta A C ε))) rfl (small h hc he)
    (by rw [Rat.cast_zero]; exact Bits.zero)
end GraphRegularity.Gate.Calib
