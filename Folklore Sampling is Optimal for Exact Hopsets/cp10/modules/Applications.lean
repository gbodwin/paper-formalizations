import Packing
namespace BH.Source
open Finset MeasureTheory
open Classical

theorem lemma2_graph (M C m q : ℕ) (fit : 4*(m+1)*C ≤ M) :
    ∀ᵐ w ∂law m interval, ∀ a : Label, Start4 M C q a →
      Geodesic4 M C m (offsets w) (track (shifted m q w) a) := by
  filter_upwards [strict_ae m q] with w hw
  intro a ha
  refine strict_path4 _ _ _ _ _ (slope q a.1) (route_shift M C m q fit a ha w) ?_
  intro i _
  rw [rise,vertical_eq,track_next,Prod.snd_add,add_sub_cancel_left]
  exact hw a.1 i

theorem lemma3_graph (m q i : ℕ) (hi : i < m) (a b : Label) (lt : a.1 < b.1)
    (A : Set (Space m ℝ)) (past : Past (draws m clip) i A)
    (meet : ∀ w ∈ A, track (shifted m q w) a i = track (shifted m q w) b i) :
    min (slope q b.1 - slope q a.1) 1 * (law m interval).real A ≤
      (law m interval).real (A ∩ {w | track (shifted m q w) a (i+1) ≠
        track (shifted m q w) b (i+1)}) := by
  let d := slope q a.1
  let e := slope q b.1
  let B := {t ∈ Set.Ioo (0:ℝ) 1 | nearStep d t ≠ nearStep e t}
  have ms : MeasurableSet B :=
    measurableSet_Ioo.inter (measurableSet_eq_fun (near_meas d) (near_meas e)).compl
  have sub : B ⊆ Set.Ioo 0 1 := fun _ h => h.1
  have le : d ≤ e := div_le_div_of_nonneg_right (Nat.cast_le.mpr lt.le) (Nat.cast_nonneg q)
  have h := lemma3 d e le (nearStep d) (nearStep e)
    (fun t _ => near_abs _ t) (fun t _ => near_abs _ t)
  have fin : volume B ≠ ⊤ := ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; simp) (measure_mono sub)
  have hit : min (e-d) 1 ≤ volume.real B := (ENNReal.ofReal_le_iff_le_toReal fin).mp h
  apply (mul_le_mul_of_nonneg_right hit measureReal_nonneg).trans
  rw [← fresh_interval (m:=m) (i:=i) (by omega) A past B ms sub]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro w ⟨ha,hb⟩
  refine ⟨ha,?_⟩
  intro eq
  rw [track_next,track_next,meet w ha] at eq
  exact hb.2 (Int.cast_injective (α:=ℝ) (congrArg Prod.snd (add_left_cancel eq)))

noncomputable def candidate (R : ℝ) (x y : ℕ → ℝ) (p : Point) (t : ℕ) (move : Bool) :
    Option Point :=
  let z := p + (if move then (x (t+1)-x t,y (t+1)-y t) else (0 : Point))
  if Box R z then some z else none

theorem lemma10_graph (m k i j l : ℕ) (hi : i < m) (jl : j < l) (hl : l < k+2)
    (R : ℝ) (x y : ℕ → ℝ) (up : ∀ t < k+1, y t < y (t+1)) (p : Point)
    (A : Set (ChSpace m k)) (past : Past (indexAt m k) i A) :
    ((l:ℝ)-j)/(k+2:ℝ) * (law m (uniformFin k)).real A ≤
    (law m (uniformFin k)).real (A ∩ {w | ∀ z,
      candidate R x y p (indexAt m k i w) (decide (indexAt m k i w < j)) = some z →
      candidate R x y p (indexAt m k i w) (decide (indexAt m k i w < l)) ≠ some z}) := by
  have dis : ∀ t < k+2-1, ∀ z, candidate R x y p t true = some z →
      candidate R x y p t false ≠ some z := by
    intro t ht z ht' hf
    have lt := up t (by omega)
    simp [candidate] at ht' hf
    have h := congrArg Prod.snd (ht'.2.trans hf.2.symm)
    simp only [Prod.snd_add] at h
    linarith
  let S := (range (k+1)).filter fun t => ∀ z,
    candidate R x y p t (decide (t < j)) = some z →
    candidate R x y p t (decide (t < l)) ≠ some z
  have h : ((l:ℝ)-j)/(k+2:ℝ) ≤ S.card/(k+1:ℝ) := by
    have val := split_or_stop j l (k+2) jl hl _ dis
    dsimp only at val
    rw [show k+2-1 = k+1 by omega,show (↑(k+2:ℕ):ℝ)-1 = k+1 by push_cast;ring] at val
    push_cast at val
    dsimp only [S]
    convert val using 1
    congr 4
  apply (mul_le_mul_of_nonneg_right h measureReal_nonneg).trans
  rw [← fresh_index (m:=m) (k:=k) (i:=i) (by omega) A past S (filter_subset _ _)]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro w hw
  have hs : indexAt m k i w ∈ S := hw.2
  unfold S at hs
  exact ⟨hw.1,(mem_filter.mp hs).2⟩

theorem proposition7_graph (m k : ℕ) (x y : ℕ → ℝ) (r R : ℝ)
    (h : ConvexData k r x y) (hR : 0 < R)
    (scale : (m:ℝ)*(16*r^3/(k+2:ℝ)) ≤ R/8) :
    1/2 ≤ (law m (uniformFin k)).real {w |
      ∀ a : Label, Central R a.2 → Route5 R x y (fun i => indexAt m k i w) m
        (track (chordSteps m k x y w) a)} := by
  obtain ⟨S,half,ok⟩ := proposition7
    (fun w : ChSpace m k => fun i => chord x y (indexAt m k i w))
    m R _ hR scale (fun _ _ _ => Real.sqrt_nonneg _)
      (fun i _ => index_average m k i _ _ (average_chord h))
  apply (equiprobable m k S half).trans
  refine measureReal_mono ?_ (measure_ne_top _ _)
  exact fun w hw a ha => route_chord h w (ok w hw) a ha

end BH.Source
