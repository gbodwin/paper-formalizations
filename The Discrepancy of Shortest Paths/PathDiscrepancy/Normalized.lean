import PathDiscrepancy.Spectrum

/-! Definition 1.4 and §8. With m rows and squared mass S, the squared
normalized discrepancy of a signing is S/m. All inequalities are cleared
of denominators. The row index set stays fixed when columns are removed. -/
namespace PathDiscrepancy.RMS
open Finset
universe u v
variable {X : Type u} {I : Type v} [DecidableEq X]
variable {P : Finset I} {S : Finset X} {row : I → Finset X}

def Lower (P : Finset I) (S : Finset X) (row : I → Finset X) (n B : ℕ) : Prop :=
  0 < P.card ∧ ∃ Y ⊆ S, ∀ c, n * P.card^2 ≤ B * (squares P row Y c)^2

theorem upper {Y : Finset X} {c : X → Bool} {B : ℕ}
    (h : ∀ i ∈ P, (linearAnswer Y (row i) c).natAbs^2 ≤ B) :
    squares P row Y c ≤ P.card * B := by
  calc
    _ ≤ ∑ _ ∈ P, B := sum_le_sum (fun i hi => h i hi)
    _ = _ := by simp

theorem restrict_rows {Y : Finset X} (c : X → Bool) (row' : I → Finset X)
    (h : ∀ i ∈ P, Y ∩ row i = Y ∩ row' i) :
    squares P row Y c = squares P row' Y c := by
  apply sum_congr rfl
  intro i hi
  rw [linearAnswer_eq,linearAnswer_eq,h i hi]

theorem Lower.retain {n B : ℕ} (hard : Lower P S row n B)
    (T : Finset X) (row' : I → Finset X) (sub : S ⊆ T)
    (h : ∀ i ∈ P, S ∩ row i = S ∩ row' i) :
    Lower P T row' n B := by
  obtain ⟨pos,Y,hy,low⟩ := hard
  refine ⟨pos,Y,hy.trans sub,fun c => ?_⟩
  have eq : ∀ i ∈ P, Y ∩ row i = Y ∩ row' i := by
    intro i hi
    simpa only [← inter_assoc,inter_eq_left.mpr hy] using congrArg (Y ∩ ·) (h i hi)
  rw [← restrict_rows c row' eq]
  exact low c

theorem trace_mass {T Q n C M : ℕ} (ht : 0 < T) (ratio : n*Q ≤ (C+2)*T^2)
    (bound : T^5 ≤ 4608 * (n*Q)^2 * M) : T ≤ 4608*(C+2)^2*M := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos ht (n := 4))
  calc
    _ = T^5 := by ring
    _ ≤ _ := bound
    _ ≤ 4608 * ((C+2)*T^2)^2 * M :=
      Nat.mul_le_mul_right M (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ratio _))
    _ = _ := by ring

/-- The selected p layered rows, exactly as on p. 32. This deduction does
not insert extra rows or assert a lower bound on the RMS of an all-pairs table. -/
theorem layered {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (ext : LarsenSpectral.{u,v,_} R)
    {layer : X → ℕ} {L D : ℕ} (h : LayeredInput P S row layer L D)
    (k C F : ℕ) (size : L ≤ 2^k) (many : S.card * (k+1) ≤ P.card)
    (degree : S.card * D ≤ C * (P.card * L)) (scale : S.card ≤ (F*L)^2)
    (pPos : 0 < P.card) (len : 0 < L) :
    Lower P S row S.card (F^2 * (4608*(C+2)^2)^2) := by
  have wide : S.card ≤ P.card := by rw [Nat.mul_succ] at many; omega
  obtain ⟨i,hi⟩ := card_pos.mp pPos
  have hn := (show 0 < (row i).card by rw [h.length _ hi]; exact len).trans_le
    (card_le_card (h.inside i hi))
  have ht : 0 < traceOne P S row := by rw [h.trace]; exact Nat.mul_pos pPos len
  obtain ⟨Y,hy,hard⟩ := rms_trace ext h.inside wide hn ht
  refine ⟨pPos,Y,hy,fun c => ?_⟩
  have mass := trace_mass ht (h.ratio k C size many degree) (hard c)
  rw [h.trace] at mass
  calc
    _ ≤ (F*L)^2 * P.card^2 := Nat.mul_le_mul_right _ scale
    _ = F^2 * (P.card*L)^2 := by ring
    _ ≤ F^2 * (4608*(C+2)^2 * squares P row Y c)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left mass 2)
    _ = _ := by ring

end PathDiscrepancy.RMS
