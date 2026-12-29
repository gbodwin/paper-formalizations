import Applications
namespace BH.Source
open MeasureTheory Finset
open Classical

theorem fixed_past4 (m q i : ℕ) (a b : Label) (p : Point) :
    Past (draws m clip) i {w | track (shifted m q w) a i = p ∧ track (shifted m q w) b i = p} := by
  have meas (c : Label) : Measurable (fun w => track (shifted m q w) c i) := by
    have step (t : ℕ) : Measurable (fun w => shifted m q w c.1 t) :=
      measurable_const.prodMk ((measurable_of_countable (fun z : ℤ => (z:ℝ))).comp
        ((near_meas (slope q c.1)).comp (clip_meas.comp (measurable_pi_apply (pick m t)))))
    exact measurable_const.add (Finset.measurable_fun_sum _ (fun t _ => step t))
  refine ⟨(measurableSet_eq_fun (meas a) measurable_const).inter
    (measurableSet_eq_fun (meas b) measurable_const),?_⟩
  intro w v same hw
  have eq (c : Label) : track (shifted m q w) c i = track (shifted m q v) c i := by
    unfold track
    congr 1
    apply sum_congr rfl
    intro t ht
    simp only [shifted,same t (mem_range.mp ht)]
  exact ⟨(eq a).symm.trans hw.1,(eq b).symm.trans hw.2⟩

theorem split4_at (m q i : ℕ) (hi : i < m) (a b : Label) (lt : a.1 < b.1) (p : Point) :
    let A := {w | track (shifted m q w) a i = p ∧ track (shifted m q w) b i = p}
    min (slope q b.1 - slope q a.1) 1 * (law m interval).real A ≤
      (law m interval).real (A ∩ {w | track (shifted m q w) a (i+1) ≠
        track (shifted m q w) b (i+1)}) :=
  lemma3_graph m q i hi a b lt _ (fixed_past4 m q i a b p) (fun _ h => h.1.trans h.2.symm)

noncomputable def meet5 (m k : ℕ) (R : ℝ) (x y : ℕ → ℝ) (a b : Label)
    (i : ℕ) (p : Point) : Set (ChSpace m k) :=
  {w | (i,p) ∈ stopped R (chordSteps m k x y w) (m+1) a ∧
       (i,p) ∈ stopped R (chordSteps m k x y w) (m+1) b}

theorem fixed_past5 (m k : ℕ) (R : ℝ) (x y : ℕ → ℝ) (a b : Label) (i : ℕ) (p : Point) :
    Past (indexAt m k) i (meet5 m k R x y a b i p) := by
  refine ⟨(Set.toFinite _).measurableSet,?_⟩
  intro w v same hw
  have eq (c : Label) (u : ℕ) (hu : u ≤ i) :
      track (chordSteps m k x y w) c u = track (chordSteps m k x y v) c u := by
    unfold track
    congr 1
    apply sum_congr rfl
    intro t ht
    simp only [chordSteps,same t (lt_of_lt_of_le (mem_range.mp ht) hu)]
  have keep (c : Label) (h : (i,p) ∈ stopped R (chordSteps m k x y w) (m+1) c) :
      (i,p) ∈ stopped R (chordSteps m k x y v) (m+1) c := by
    simp only [stopped,mem_filter,on_track] at h ⊢
    exact ⟨⟨h.1.1,(eq c i le_rfl).symm.trans h.1.2⟩,fun t ht => by rw [← eq c t ht]; exact h.2 t ht⟩
  exact ⟨keep a hw.1,keep b hw.2⟩

theorem split5_at (m k i : ℕ) (hi : i < m) (a b : Label) (ab : a.1 < b.1) (hb : b.1 < k+2)
    (R : ℝ) (x y : ℕ → ℝ) (up : ∀ t < k+1, y t < y (t+1)) (p : Point) :
    let A := meet5 m k R x y a b i p
    ((b.1:ℝ)-a.1)/(k+2:ℝ) * (law m (uniformFin k)).real A ≤
      (law m (uniformFin k)).real (A ∩ {w | ∀ z,
        candidate R x y p (indexAt m k i w) (decide (indexAt m k i w < a.1)) = some z →
        candidate R x y p (indexAt m k i w) (decide (indexAt m k i w < b.1)) ≠ some z}) :=
  lemma10_graph m k i a.1 b.1 hi ab hb R x y up p _ (fixed_past5 m k R x y a b i p)

theorem actual_next {m k : ℕ} (R : ℝ) (x y : ℕ → ℝ) (w : ChSpace m k)
    (a : Label) (i : ℕ) (hi : i < m) (p : Point) (z : Point)
    (hp : (i,p) ∈ stopped R (chordSteps m k x y w) (m+1) a) :
    candidate R x y p (indexAt m k i w) (decide (indexAt m k i w < a.1)) = some z ↔
    (i+1,z) ∈ stopped R (chordSteps m k x y w) (m+1) a := by
  simp only [stopped,mem_filter,on_track] at hp ⊢
  let F := chordSteps m k x y w
  have e : track F a (i+1) = p + choice x y a.1 (indexAt m k i w) := by
    rw [track_next,hp.1.2]
    rfl
  have cand : candidate R x y p (indexAt m k i w) (decide (indexAt m k i w < a.1)) =
      if Box R (track F a (i+1)) then some (track F a (i+1)) else none := by
    rw [e]
    by_cases h : indexAt m k i w < a.1 <;> simp [candidate,choice,h]
  rw [cand]
  split
  · rename_i box
    simp only [Option.some.injEq]
    refine ⟨fun hz => ⟨⟨by omega,hz⟩,?_⟩,fun h => h.1.2⟩
    intro t ht
    rcases lt_or_eq_of_le ht with h|h
    · exact hp.2 t (by omega)
    exact h.symm ▸ box
  rename_i out
  exact ⟨(fun e => by cases e),fun h => (out (h.2 (i+1) le_rfl)).elim⟩

theorem available4 (M C m q i : ℕ) (fit : 4*(m+1)*C ≤ M) (hi : i < m)
    (w : Space m ℝ) (a : Label) (st : Start4 M C q a)
    (z : ℤ) (lo : 0 ≤ z) (top : z ≤ C) :
    let p := track (shifted m q w) a i
    edge4 M C (offsets w) i p (p+(0,(z:ℝ))) ((z + offsets w (i+1))^2) := by
  let P := track (shifted m q w) a
  have path := route_shift M C m q fit a st w
  have high (t : ℕ) (ht : t ≤ m) : (P t).2 ≤ a.2.2+(t:ℝ)*C := by
    induction t with
    | zero => simp [P,track]
    | succ t ih =>
      obtain ⟨v,_,hv,he⟩ := (path.2 t ht).2.2.1
      rw [vertical_eq] at he
      change (P (t+1)).2 - (P t).2 + _ = _ at he
      have hv' : (v:ℝ) ≤ C := by exact_mod_cast hv
      push_cast
      linarith [ih (by omega)]
  have row : Row M (P i) := path.1 i hi.le
  have lb : (0:ℝ) ≤ z := by exact_mod_cast lo
  have ub : (z:ℝ) ≤ C := by exact_mod_cast top
  have fit' : (4:ℝ)*((i:ℝ)+1)*C ≤ M := by
    exact_mod_cast (show 4*(i+1)*C ≤ M from le_trans (Nat.mul_le_mul_right _ (by omega)) fit)
  dsimp only
  rw [edge4_iff]
  change Row M (P i) ∧ Row M (P i + (0,(z:ℝ))) ∧ _
  refine ⟨row,?_,⟨z,lo,top,by simp⟩,by simp⟩
  obtain ⟨v,hv⟩ := row.2.1
  simp only [Row,Prod.fst_add,Prod.snd_add,add_zero]
  exact ⟨row.1,⟨v+z,by rw [hv,Int.cast_add]⟩,by linarith [row.2.2.1],
    by linarith [st.2.1,high i hi.le,Nat.cast_nonneg (α:=ℝ) M]⟩

end BH.Source
