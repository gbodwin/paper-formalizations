import ChordLaw
namespace BH.Source
open Finset MeasureTheory
open Classical

theorem equiprobable (m k : ℕ) (S : Finset (ChSpace m k))
    (half : Fintype.card (ChSpace m k) ≤ 2*S.card) :
    1/2 ≤ (law m (uniformFin k)).real (↑S) := by
  let μ := law m (uniformFin k)
  let w : ChSpace m k := fun _ => 0
  have same (v : ChSpace m k) : μ {v} = μ {w} := by
    dsimp [μ,law]
    rw [Measure.pi_singleton,Measure.pi_singleton]
    apply prod_congr rfl
    intro j _
    unfold uniformFin
    rw [PMF.toMeasure_uniformOfFintype_apply _ (measurableSet_singleton _),
        PMF.toMeasure_uniformOfFintype_apply _ (measurableSet_singleton _)]
    simp
  have val (B : Finset (ChSpace m k)) : μ.real B = B.card * μ.real {w} := by
    rw [Measure.real,← sum_measure_singleton]
    simp_rw [same]
    rw [sum_const,nsmul_eq_mul,ENNReal.toReal_mul, ENNReal.toReal_natCast]
    rfl
  have one := val univ
  rw [coe_univ,card_univ,Measure.real,measure_univ,ENNReal.toReal_one] at one
  rw [val]
  have half' : (Fintype.card (ChSpace m k):ℝ) ≤ 2*S.card := by exact_mod_cast half
  linarith only [one,mul_le_mul_of_nonneg_right half' (measureReal_nonneg (μ:=μ) (s:={w}))]

theorem index_average (m k i : ℕ) (f : ℕ → ℝ) (M : ℝ)
    (avg : (∑ t ∈ range (k+1), f t)/(k+1:ℝ) ≤ M) :
    (∑ w : ChSpace m k, f (indexAt m k i w)) ≤ Fintype.card (ChSpace m k)*M := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => Fin (k+1)) (pick m i)
  have h := Fintype.sum_equiv e.toEquiv (fun w => f (indexAt m k i w))
    (fun u => f u.1.val) (fun _ => rfl)
  rw [h,Fintype.sum_prod_type,Fintype.card_congr e.toEquiv,Fintype.card_prod,Fintype.card_fin]
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum,Fin.sum_univ_eq_sum_range f]
  push_cast
  have a := (div_le_iff₀ (show (0:ℝ) < k+1 by positivity)).mp avg
  apply (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (Fintype.card (Fin m → Fin (k+1))))).trans
  exact le_of_eq (by ring)

theorem choose_chords (m k n : ℕ) (hn : 3 ≤ n) (x y : ℕ → ℝ)
    (up : ∀ t < k+1, y t < y (t+1)) (I : Finset Label) (size : I.card ≤ n^2)
    (idx : ∀ a ∈ I, a.1 < k+2) (R M : ℝ) (hR : 0 < R)
    (scale : (m:ℝ)*M ≤ R/8)
    (avg : (∑ t ∈ range (k+1), chord x y t)/(k+1:ℝ) ≤ M) :
    ∃ w : ChSpace m k, Safe R m (fun i => chord x y (indexAt m k i w)) ∧
      Regular (chordSteps m k x y w) (m+1) n (k+2) I ∧
      Loads (chordSteps m k x y w) (m+1) n (k+2) I := by
  obtain ⟨S,half,ok⟩ := proposition7
    (fun w : ChSpace m k => fun i => chord x y (indexAt m k i w))
    m R M hR scale (fun _ _ _ => Real.sqrt_nonneg _)
      (fun i _ => index_average m k i _ M avg)
  obtain ⟨w,hw,reg,load⟩ := select_good _ _ _ _ _ hn I _ (equiprobable _ _ S half)
    (chord_joint m k n hn x y up I size idx) (ordered_chords x y up)
  exact ⟨w,ok w hw,reg,load⟩

end BH.Source
