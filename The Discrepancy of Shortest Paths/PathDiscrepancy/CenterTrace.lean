import PathDiscrepancy.Windows

/-! Gram entries only decrease upon deleting columns. All rows retain
exactly d vertices, so at most a constant factor is lost in the trace. -/
namespace PathDiscrepancy.Window
open Finset
universe u v
variable {V : Type u} {I : Type v} [DecidableEq V] {P : Finset I} {S : Finset V}
variable {row : I → Finset V} {l : V → ℕ} {d D : ℕ}

theorem restricted_trace (h : LayeredInput P S row l (4*d) D) :
    traceOne P S (center l d row) = P.card*d := by
  unfold traceOne
  rw [← Nat.cast_id P.card]
  apply trace_incidence
  · intro i _ x _
    unfold bitMatrix
    split <;> simp
  intro i hi
  have sub : center l d row i ⊆ S := (filter_subset _ _).trans (h.inside _ hi)
  rw [← sum_subset sub (fun x _ hn => by simp [bitMatrix,hn])]
  calc
    _ = ∑ _x ∈ center l d row i, (1:ℕ) :=
      sum_congr rfl fun x hx => by simp [bitMatrix,hx]
    _ = d := by simp [center,band_count h hi d (by omega)]

theorem trace_mono (P : Finset I) (S : Finset V) {r : I → Finset V}
    (sub : ∀ i, r i ⊆ row i) : traceTwo P S r ≤ traceTwo P S row := by
  have entry : ∀ i x, bitMatrix r i x ≤ bitMatrix row i x := by
    intro i x
    by_cases h : x ∈ r i
    · simp [bitMatrix,h,sub i h]
    simp [bitMatrix,h]
  have co : ∀ x y, gram P (bitMatrix r) x y ≤ gram P (bitMatrix row) x y :=
    fun x y => sum_le_sum fun i _ => Nat.mul_le_mul (entry i x) (entry i y)
  exact sum_le_sum fun x _ => sum_le_sum fun y _ => Nat.mul_le_mul (co x y) (co y x)

theorem central_mass {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (ext : RMS.LarsenSpectral.{u,v,_} R)
    (h : LayeredInput P S row l (4*d) D) (k C : ℕ) (size : 4*d ≤ 2^k)
    (many : S.card * (k+1) ≤ P.card) (degree : S.card * D ≤ C*(P.card*(4*d)))
    (pp : 0 < P.card) (pd : 0 < d) :
    ∃ Y ⊆ band l d d S, ∀ c, P.card*d ≤
      4608*(16*(C+2)+2)^2 * RMS.squares P row Y c := by
  have wide : S.card ≤ P.card := by rw [Nat.mul_succ] at many; omega
  obtain ⟨i,hi⟩ := card_pos.mp pp
  have hn := (show 0 < (row i).card by rw [h.length _ hi]; omega).trans_le
    (card_le_card (h.inside i hi))
  have sub : ∀ i, center l d row i ⊆ row i := fun _ => filter_subset _ _
  have ht : 0 < traceOne P S (center l d row) := by
    rw [restricted_trace h]; exact Nat.mul_pos pp pd
  have ratio : S.card * traceTwo P S (center l d row) ≤
      (16*(C+2)+2)*(traceOne P S (center l d row))^2 := by
    apply (Nat.mul_le_mul_left _ (trace_mono P S sub)).trans
    apply (h.ratio k C size many degree).trans
    rw [h.trace,restricted_trace h]
    calc
      _ = 16*(C+2)*(P.card*d)^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  obtain ⟨Z,hz,hard⟩ := RMS.rms_trace ext
    (fun i hi => (sub i).trans (h.inside i hi)) wide hn ht
  refine ⟨Z ∩ band l d d S, inter_subset_right,fun c => ?_⟩
  have eq : RMS.squares P row (Z ∩ band l d d S) c =
      RMS.squares P (center l d row) Z c := by
    apply sum_congr rfl
    intro j hj
    rw [linearAnswer_eq,linearAnswer_eq]
    have e : Z ∩ band l d d S ∩ row j = Z ∩ center l d row j := by
      ext x
      simp only [band,center,mem_inter,mem_filter]
      exact ⟨fun m => ⟨m.1.1,m.2,m.1.2.2⟩,fun m => ⟨⟨m.1,hz m.1,m.2.2⟩,m.2.1⟩⟩
    rw [e]
  have low := RMS.trace_mass ht ratio (hard c)
  rw [restricted_trace h] at low
  rw [eq]
  exact low

end PathDiscrepancy.Window
