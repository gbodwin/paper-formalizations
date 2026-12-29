import ShiftEdges
namespace BH.Source
open MeasureTheory Finset
open Classical

noncomputable def offsets {m : ℕ} (w : Space m ℝ) : ℕ → ℝ
  | 0 => draws m clip m w
  | i+1 => draws m clip i w

theorem no_atom (m i : ℕ) (x : ℝ) : ∀ᵐ w ∂law m interval, draws m clip i w ≠ x := by
  have h : ∀ᵐ u ∂interval, clip u ≠ x := by
    have ne : ∀ᵐ u ∂interval, u ≠ x := by
      rw [ae_iff]
      simp [interval]
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1)),ne] with u hu hn
    simpa [clip,hu.1,hu.2]
  have pres : MeasurePreserving (fun w : Space m ℝ => w (pick m i)) (law m interval) interval :=
    measurePreserving_eval (fun _ => interval) _
  exact ae_of_ae_map pres.measurable.aemeasurable (p:=fun u => clip u ≠ x) (by rw [pres.map_eq]; exact h)

theorem strict_ae (m q : ℕ) :
    ∀ᵐ w ∂law m interval, ∀ j i : ℕ,
      |(nearStep (slope q j) (draws m clip i w):ℝ)+draws m clip i w-slope q j| < 1/2 := by
  apply ae_all_iff.mpr
  intro j
  apply ae_all_iff.mpr
  intro i
  have good : ∀ᵐ w ∂law m interval, ∀ z : ℤ,
      draws m clip i w ≠ slope q j + 1/2 - z := ae_all_iff.mpr fun _ => no_atom m i _
  filter_upwards [good] with w hw
  let t := draws m clip i w
  let d := slope q j
  have ne := hw (nearStep d t)
  change t ≠ d + 1/2 - (nearStep d t:ℝ) at ne
  change |(nearStep d t:ℝ)+t-d| < 1/2
  unfold nearStep at ne ⊢
  apply abs_lt.mpr
  constructor
  · linarith [Int.lt_floor_add_one (d+1/2-t)]
  · by_contra! h
    exact ne (by linarith [Int.floor_le (d+1/2-t)])

def Start4 (M C q : ℕ) (a : Label) : Prop :=
  Row M a.2 ∧ 2*a.2.2 ≤ M ∧ 1 ≤ slope q a.1 ∧ slope q a.1 ≤ C

theorem route_shift (M C m q : ℕ) (fit : 4*(m+1)*C ≤ M) (a : Label)
    (st : Start4 M C q a) (w : Space m ℝ) :
    Route4 M C m (offsets w) (track (shifted m q w) a) := by
  let P := track (shifted m q w) a
  let z := fun i => nearStep (slope q a.1) (draws m clip i w)
  have next (i : ℕ) : P (i+1) = P i + (0,(z i:ℝ)) := track_next _ _ _
  have h (i : ℕ) : 0 ≤ z i ∧ z i ≤ (C:ℤ) := by
    let d := slope q a.1
    let t := draws m clip i w
    have lt : 0 < t ∧ t < 1 := clip_in _
    have lo : 1 ≤ d := st.2.2.1
    have hi : d ≤ C := st.2.2.2
    have low : 0 ≤ z i := Int.floor_nonneg.mpr (show 0 ≤ d + 1/2 - t by linarith)
    have high : (z i:ℝ) < (C:ℝ)+1 := by
      change (⌊d + 1/2 - t⌋:ℝ) < (C:ℝ)+1
      linarith [Int.floor_le (d+1/2-t)]
    have zz : z i < (C:ℤ)+1 := by exact_mod_cast high
    exact ⟨low,by omega⟩
  have r (i : ℕ) : (P i).1 = 0 ∧ (∃ v : ℤ, (P i).2 = v) ∧ 1 ≤ (P i).2 ∧
      (P i).2 ≤ a.2.2 + (i:ℝ)*C := by
    induction i with
    | zero =>
      have e : P 0 = a.2 := by simp [P,track]
      rw [e]
      exact ⟨st.1.1,st.1.2.1,st.1.2.2.1,by simp⟩
    | succ i ih =>
      obtain ⟨f,⟨v,hv⟩,l,u⟩ := ih
      have lo : (0:ℝ) ≤ z i := by exact_mod_cast (h i).1
      have hi : (z i:ℝ) ≤ C := by exact_mod_cast (h i).2
      rw [next]
      simp only [Prod.fst_add,Prod.snd_add,add_zero,Nat.cast_succ]
      exact ⟨f,⟨v+z i,by rw [hv,Int.cast_add]⟩,by linarith,by linarith⟩
  have rows (i : ℕ) (hi : i ≤ m) : Row M (P i) := by
    obtain ⟨f,u,l,b⟩ := r i
    have hh : 2*((i:ℝ)*C) ≤ M := by
      exact_mod_cast (show 2*(i*C) ≤ M from le_trans
        (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)) fit)
    exact ⟨f,u,l,by linarith [st.2.1]⟩
  refine ⟨rows,?_⟩
  intro i hi
  refine ⟨rows i hi.le,rows (i+1) hi,⟨z i,(h i).1,(h i).2,?_⟩,rfl⟩
  rw [vertical_eq]
  change (P (i+1)).2-(P i).2+_ = _
  rw [next]
  simp

theorem graph4 (M C m q n : ℕ) (hq : 1 ≤ q) (hn : 3 ≤ n) (fit : 4*(m+1)*C ≤ M)
    (I : Finset Label) (size : I.card ≤ n^2) (starts : ∀ a ∈ I, Start4 M C q a) :
    ∃ w : Space m ℝ, (∀ a ∈ I, Geodesic4 M C m (offsets w) (track (shifted m q w) a)) ∧
      Regular (shifted m q w) (m+1) n q I ∧ Loads (shifted m q w) (m+1) n q I := by
  let good := {w : Space m ℝ | ∀ j i : ℕ,
      |(nearStep (slope q j) (draws m clip i w):ℝ)+draws m clip i w-slope q j| < 1/2}
  have mass : 1/2 ≤ (law m interval).real good := by
    have e : good =ᵐ[law m interval] Set.univ := by
      filter_upwards [strict_ae m q] with w hw
      exact propext (iff_of_true hw (Set.mem_univ _))
    rw [Measure.real,measure_congr e,measure_univ,ENNReal.toReal_one]
    norm_num
  obtain ⟨w,hw,reg,ld⟩ := select_good _ _ _ _ _ hn I good mass
    (shift_joint m q n hq hn I size) (ordered_shifts m q)
  refine ⟨w,?_,reg,ld⟩
  intro a ha
  refine strict_path4 _ _ _ _ _ (slope q a.1) (route_shift M C m q fit a (starts a ha) w) ?_
  intro i _
  rw [rise,vertical_eq,track_next,Prod.snd_add,add_sub_cancel_left]
  exact hw a.1 i

end BH.Source
