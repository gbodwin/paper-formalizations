import Joint
namespace BH.Source
open MeasureTheory Finset
open Classical
noncomputable def nearStep (d t : ℝ) := ⌊d + 1/2 - t⌋
noncomputable def slope (q j : ℕ) : ℝ := j / (q:ℝ)
noncomputable def shifted (m q : ℕ) (w : Space m ℝ) : Step :=
  fun j i => (0, nearStep (slope q j) (draws m clip i w))

theorem near_meas (d : ℝ) : Measurable (nearStep d) := by
  have fl : Measurable (Int.floor : ℝ → ℤ) :=
    measurable_to_countable fun z => by
      simpa only [Int.preimage_floor_singleton] using measurableSet_Ico
  exact fl.comp (measurable_const.sub measurable_id)

theorem near_abs (d t : ℝ) : |(nearStep d t:ℝ)+t-d| ≤ 1/2 := by
  unfold nearStep
  apply abs_le.mpr
  constructor <;> linarith [Int.floor_le (d+1/2-t),Int.lt_floor_add_one (d+1/2-t)]

theorem ordered_shifts (m q : ℕ) (w : Space m ℝ) : Ordered (shifted m q w) := by
  intro j k hj i
  constructor
  · apply Int.cast_le.mpr
    apply Int.floor_mono
    have le : slope q j ≤ slope q k :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hj) (Nat.cast_nonneg q)
    linarith
  exact fun e => Prod.ext rfl e

theorem diff_meas (m q : ℕ) (a b : Label) (i : ℕ) :
    Measurable (fun w => diff (shifted m q w) a b i) := by
  induction i with
  | zero => simp [diff,track,measurable_const]
  | succ i ih =>
    have inc (j : ℕ) : Measurable (fun w => (shifted m q w j i).2) :=
      (measurable_of_countable (fun z : ℤ => (z:ℝ))).comp
        ((near_meas (slope q j)).comp (clip_meas.comp (measurable_pi_apply (pick m i))))
    simp only [diff_next]
    exact ih.add ((inc _).sub (inc _))

theorem shift_pair (m q n : ℕ) (hq : 1 ≤ q) (hn : 3 ≤ n) (a b : Label) (ab : a.1 < b.1) :
    (law m interval).real {w | ¬ Small (shifted m q w) (m+1) n q a b} ≤ 1/(n:ℝ)^8 := by
  let d := slope q a.1
  let e := slope q b.1
  have hq' : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have de : d < e := (div_lt_div_iff_of_pos_right hq').mpr (by exact_mod_cast ab)
  let D := fun i w => diff (shifted m q w) a b i
  let F := draws m clip
  by_cases gap : e-d < 1
  · have ms : MeasurableSet {t ∈ Set.Ioo (0:ℝ) 1 | nearStep d t ≠ nearStep e t} :=
      measurableSet_Ioo.inter (measurableSet_eq_fun (near_meas d) (near_meas e)).compl
    have h := lemma4 (law m interval) F (nearStep d) (nearStep e) d e de gap
      (fun t _ => near_abs d t) (fun t _ => near_abs e t) ms D (m+1) n (by exact_mod_cast hn)
      (by intros; simp [D,diff,track])
      (fun i => measurableSet_eq_fun (diff_meas m q a b i) measurable_const)
      (fun i w => diff_next _ a b i) (fun i w => clip_in _)
      (fun i hi => fresh_interval (m:=m) (i:=i) (by omega))
    have eq : 8*Real.log n/(e-d) = 8*q*Real.log n / ((b.1:ℝ)-a.1) := by
      dsimp [d,e,slope]
      rw [← sub_div,div_div_eq_mul_div]
      ring
    rw [eq] at h
    apply le_trans _ h
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro w hw
    exact (small_tail (F:=shifted m q) (w:=w) (a:=a) (b:=b) (n:=n) (q:=q) (L:=m+1) hw).2
  · have h := lemma4_far F d e (le_of_not_gt gap) D (m+1) (fun i w => diff_next _ a b i)
    have emp : {w | ¬ Small (shifted m q w) (m+1) n q a b} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro w hw
      exact (not_lt_of_ge (h w))
        (small_tail (F:=shifted m q) (w:=w) (a:=a) (b:=b) (n:=n) (q:=q) (L:=m+1) hw).1
    rw [emp,measureReal_empty]
    positivity

theorem shift_joint (m q n : ℕ) (hq : 1 ≤ q) (hn : 3 ≤ n) (I : Finset Label)
    (size : I.card ≤ n^2) :
    (law m interval).real {w | ¬ Regular (shifted m q w) (m+1) n q I} ≤ 1/(n:ℝ)^4 :=
  joint _ _ _ _ _ hn _ size fun a _ b _ => shift_pair m q n hq hn a b
end BH.Source
