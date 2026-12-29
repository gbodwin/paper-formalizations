import UniqueShortestPaths.Reduced
import UniqueShortestPaths.Trivial

/-! §2.3. Real coefficients. A compact optimization problem replaces
the proposed descent on a real-valued potential. -/
noncomputable section
namespace UniqueShortestPaths.Reduction
open Finset Set
open scoped Classical
variable {V I : Type*}

theorem unit_load (p : Path V) (e : Arc V) (h : 0 < p.flow e) : 1 ≤ p.flow e := by
  induction p with
  | last => simp [Path.flow] at h
  | step a p ih =>
    by_cases he : e.val = (a,p.source)
    · simpa [Path.flow,edge_apply,he] using p.nonneg e
    exact (show (1 : ℝ) ≤ p.flow e from ih (by simpa [Path.flow,edge_apply,he] using h)).trans
      (le_add_of_nonneg_left (edge_nonneg _ _ e))

theorem zero_ends (p : Atom V) (h : p.val.flow = 0) : p.val.ends = 0 := by
  have hp := atom_proper p
  rcases p with ⟨p,_⟩
  cases p with
  | last a => simp [Path.ends,Path.source,Path.target]
  | step a p =>
    have h' := Path.flow_head (a := a) (p := p) hp.1
    exact False.elim (by change (Path.step a p).flow = 0 at h; rw [h] at h'; exact lt_irrefl _ h')

variable [Fintype V]

theorem initial_path (p : Path V) :
    ∃ W : Weights V, 0 ≤ W ∧ boundary W = p.boundary := by
  let q := Path.step p.source (.last p.target)
  by_cases he : p.source = p.target
  · let a : Atom V := ⟨.last p.source,.inl (by simp [Path.Simple,Path.nodes])⟩
    obtain ⟨W,hn,_,hl,hd⟩ := decompose_fibre (decompose (walk_flow p)) a rfl he
    refine ⟨W,hn,?_⟩
    rw [boundary_eq,hl,hd,one_smul,Path.boundary]
    change p.flow - edge p.source p.source = p.flow - edge p.source p.target
    rw [he]
  let a : Atom V := ⟨q,.inl (by simp [q,Path.Simple,Path.nodes,he])⟩
  obtain ⟨W,hn,_,hl,hd⟩ := decompose_fibre (decompose (walk_flow p)) a rfl rfl
  exact ⟨W,hn,by rw [boundary_eq,hl,hd,one_smul];rfl⟩

theorem initial [Fintype I] (P : I → Path V) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ A : Weights V, 0 ≤ A ∧ boundary A = ∑ i, w i • (P i).boundary := by
  choose W hn he using fun i => initial_path (P i)
  exact ⟨∑ i, w i • W i,sum_nonneg fun i _ => smul_nonneg (hw i) (hn i),
    by simp [map_sum,he]⟩

def clean (W : Weights V) : Weights V := fun p => if p.val.flow = 0 then 0 else W p

theorem clean_nn {W : Weights V} (h : 0 ≤ W) : 0 ≤ clean W := by
  intro p
  unfold clean
  split
  · exact le_rfl
  exact h p

theorem clean_total (W : Weights V) (g : Path V → Vector V)
    (hz : ∀ p : Atom V, p.val.flow = 0 → g p.val = 0) :
    total g (clean W) = total g W := by
  rw [total_def,total_def]
  apply sum_congr rfl
  intro p _
  by_cases he : p.val.flow = 0
  · simp [hz p he]
  simp [clean,he]

theorem clean_load (W : Weights V) : load (clean W) = load W :=
  clean_total W _ (fun _ h => h)

theorem clean_boundary (W : Weights V) : boundary (clean W) = boundary W := by
  rw [boundary_eq,boundary_eq,clean_load,clean_total W _ zero_ends]

def massOf (W : Weights V) := ∑ e, load W e

theorem bounded {W : Weights V} (h : 0 ≤ W) (p : Atom V) :
    clean W p ≤ massOf W := by
  have nn : 0 ≤ load W := total_nn h Path.nonneg
  unfold clean
  split
  · exact sum_nonneg fun e _ => nn e
  next hp =>
    obtain ⟨e,he⟩ : ∃ e, 0 < p.val.flow e := by
      by_contra! hn
      exact hp (funext fun e => le_antisymm (hn e) (p.val.nonneg e))
    refine le_trans ?_ (single_le_sum (f := load W) (fun e _ => nn e) (mem_univ e))
    rw [load,total_def,Finset.sum_apply]
    exact (le_mul_of_one_le_right (h p) (unit_load _ _ he)).trans
      (single_le_sum (f := fun q : Atom V => W q * q.val.flow e)
        (fun q _ => mul_nonneg (h q) (q.val.nonneg e)) (mem_univ p))

theorem least (A : Weights V) (hn : 0 ≤ A) :
    ∃ W, 0 ≤ W ∧ boundary W = boundary A ∧
      ∀ Y, 0 ≤ Y → boundary Y = boundary A → ¬ load Y < load W := by
  let K := Set.Icc (0 : Weights V) (fun _ => massOf A) ∩ {W | boundary W = boundary A}
  have hc : IsCompact K := isCompact_Icc.inter_right
    (isClosed_eq (boundary (V := V)).continuous_of_finiteDimensional continuous_const)
  have hm : Continuous (massOf (V := V)) := by
    unfold massOf
    exact continuous_finsetSum _ (fun e _ => (continuous_apply e).comp
      (load (V := V)).continuous_of_finiteDimensional)
  have ha : clean A ∈ K := ⟨⟨clean_nn hn,bounded hn⟩,clean_boundary A⟩
  obtain ⟨W,hw,hmin⟩ := hc.exists_isMinOn ⟨_,ha⟩ hm.continuousOn
  refine ⟨W,hw.1.1,hw.2,fun Y hy hb hl => ?_⟩
  have hlt : massOf Y < massOf W := by
    obtain ⟨e,he⟩ := Pi.lt_def.mp hl |>.2
    exact sum_lt_sum (fun i _ => hl.le i) ⟨e,mem_univ _,he⟩
  have hwa : massOf W ≤ massOf A := by simpa [massOf,clean_load] using hmin ha
  have hY : clean Y ∈ K :=
    ⟨⟨clean_nn hy,fun p => (bounded hy p).trans (hlt.le.trans hwa)⟩,(clean_boundary Y).trans hb⟩
  exact hlt.not_ge (by simpa [massOf,clean_load] using hmin hY)

end UniqueShortestPaths.Reduction

end

/-! Replace a positive amount of an occurrence by a path that it skips.
Only boundary equality is required for Fact 2.7. Decomposition supplies
a finite replacement even when this splice would repeat vertices. -/
noncomputable section
namespace UniqueShortestPaths.Reduction
open scoped Classical
variable {V : Type*} [Fintype V]

theorem exchange {p q : Atom V} {e : Arc V} (hp : 0 < p.val.flow e)
    (hq : 0 < q.val.ends e) :
    ∃ B : Weights V, 0 ≤ B ∧ boundary B = p.val.boundary + q.val.boundary ∧
      load B < p.val.flow + q.val.flow := by
  have he : e.val = (q.val.source,q.val.target) := by
    by_contra h
    simp [Path.ends,edge_apply,h] at hq
  have hle : q.val.ends ≤ p.val.flow := by
    intro a
    by_cases h : a = e
    · subst a
      simpa [Path.ends,edge_apply,he] using unit_load p.val e hp
    have h' : a.val ≠ (q.val.source,q.val.target) :=
      fun ha => h (Subtype.ext (ha.trans he.symm))
    simpa [Path.ends,edge_apply,h'] using p.val.nonneg a
  let f := p.val.flow + q.val.flow - q.val.ends
  have nn : 0 ≤ f := sub_nonneg.mpr (hle.trans (le_add_of_nonneg_right q.val.nonneg))
  have hi : incidence f = incidence p.val.flow := by simp [f,Path.ends]
  obtain ⟨B,hB,hf⟩ := fibre_exists p nn hi
  refine ⟨B,hB.nn,?_,?_⟩
  · rw [boundary_eq,hf,hB.ends]
    unfold f Path.boundary Path.ends
    abel
  rw [hf]
  exact sub_lt_self _ (lt_of_le_of_ne (ends_nn _) (fun h => hq.ne (congrFun h e)))

theorem no_overlap {W : Weights V} (hn : 0 ≤ W)
    (hmin : ∀ Y, 0 ≤ Y → boundary Y = boundary W → ¬ load Y < load W) :
    Separate W := by
  rw [separate_iff hn]
  intro p q hp hq e hpe hqe
  obtain ⟨B,hB,hb,hl⟩ := exchange (p := p) (q := q) hpe hqe
  let r := min (W p) (W q) / 2
  have hr : 0 < r := half_pos (lt_min hp hq)
  let A := point p + point q
  have hcost : r • A ≤ W := by
    intro i
    have h1 : r * point p i ≤ W i / 2 := by
      by_cases he : i = p
      · subst i
        simpa [point] using div_le_div_of_nonneg_right (min_le_left (W p) (W q)) (show (0:ℝ) ≤ 2 by norm_num)
      simpa [point,he] using div_nonneg (show 0 ≤ W i from hn i) (by norm_num : (0:ℝ) ≤ 2)
    have h2 : r * point q i ≤ W i / 2 := by
      by_cases he : i = q
      · subst i
        simpa [point] using div_le_div_of_nonneg_right (min_le_right (W p) (W q)) (show (0:ℝ) ≤ 2 by norm_num)
      simpa [point,he] using div_nonneg (show 0 ≤ W i from hn i) (by norm_num : (0:ℝ) ≤ 2)
    change r * (point p i + point q i) ≤ W i
    rw [mul_add]
    linarith
  apply hmin (W - r • A + r • B) (add_nonneg (sub_nonneg.mpr hcost) (smul_nonneg hr.le hB))
  · rw [map_add,map_sub,map_smul,map_smul,hb]
    simp [A,boundary]
  rw [map_add,map_sub,map_smul,map_smul]
  have hlt : r • load B < r • load A := by
    rw [show load A = p.val.flow + q.val.flow by simp [load,A]]
    obtain ⟨hle,e,he⟩ := Pi.lt_def.mp hl
    exact Pi.lt_def.mpr ⟨fun i => mul_le_mul_of_nonneg_left (hle i) hr.le,
      e,mul_lt_mul_of_pos_left he hr⟩
  exact (add_lt_add_of_le_of_lt le_rfl hlt).trans_eq (sub_add_cancel _ _)

theorem long {W : Weights V} (hn : 0 ≤ W) (hs : Separate W) (p : Atom V)
    (hp : 0 < clean W p) : 3 ≤ p.val.nodes.length := by
  have ha := atom_proper p
  have ne : p.val.flow ≠ 0 := fun h => by simp [clean,h] at hp
  have hw : 0 < W p := by simpa [clean,ne] using hp
  have hh := (separate_iff hn).mp hs p p hw hw
  rcases p with ⟨p,h⟩
  cases p with
  | last => exact (ne rfl).elim
  | step a p =>
    cases p with
    | last b =>
      have hne : a ≠ b := ha.1
      exact (hh _ (Path.flow_head (p := Path.last b) hne) (by simp [Path.ends,Path.source,Path.target,edge_apply])).elim
    | step b q => cases q <;> simp [Path.nodes]

end UniqueShortestPaths.Reduction

end

/-! Fact 2.6. Read a subwalk along a simple path. -/
noncomputable section
namespace UniqueShortestPaths.Reduction
open Finset
open scoped Classical
variable {V I J : Type*}

theorem follows_prefix {p q : Path V} (hp : p.Simple) (hq : q.Proper)
    (hu : q.Uses p.flow) (hs : q.source = p.source) : q.nodes <+: p.nodes := by
  induction p generalizing q with
  | last a =>
    cases q with
    | last b => exact (show b = a from hs) ▸ List.prefix_rfl
    | step b q => have hh := hu _ (Path.flow_head hq.1); simp [Path.flow] at hh
  | step a p ih =>
    obtain ⟨ha,hp'⟩ := List.nodup_cons.mp hp
    cases q with
    | last b => exact ⟨p.nodes,by simp [Path.nodes, show b = a from hs]⟩
    | step b q =>
      change b = a at hs
      subst b
      have hnext : q.source = p.source := by
        by_contra hn
        let e : Arc V := ⟨(a,q.source),hq.1⟩
        have hh : 0 < p.flow e := by simpa [Path.flow,edge_apply,e,hn] using hu e (Path.flow_head hq.1)
        exact ha (Path.source_of_flow hh)
      obtain ⟨r,hr⟩ := ih hp' hq.2 (Path.tail_restrict ha hq hu).2 hnext
      exact ⟨r,by simp [Path.nodes,hr]⟩

theorem follows_segment {p q : Path V} (hp : p.Simple) (hq : q.Proper)
    (hu : q.Uses p.flow) (hne : q.source ≠ q.target) : q.nodes <:+: p.nodes := by
  cases q with
  | last => exact (hne rfl).elim
  | step b q =>
    induction p with
    | last a => have hh := hu _ (Path.flow_head hq.1); simp [Path.flow] at hh
    | step a p ih =>
      by_cases h : b = a
      · exact (follows_prefix hp hq hu h).isInfix
      obtain ⟨ha,hp'⟩ := List.nodup_cons.mp hp
      apply List.infix_cons
      apply ih hp'
      intro e he
      by_cases he' : e.val = (b,q.source)
      · simpa [Path.flow,edge_apply,he',h] using hu e he
      exact (Path.tail_restrict ha hq hu).2 e (by simpa [Path.flow,edge_apply,he'] using he)

end UniqueShortestPaths.Reduction

end
/-! §2.3. Restore one trivial prescription. Redistribute the portion
of its rival that avoids the direct arc to the other commodities.
Their rigidity forces this portion to lie along a single simple path. -/
noncomputable section
namespace UniqueShortestPaths.Reduction
open Finset
open scoped Classical
variable {I V : Type*}

theorem distribute [Fintype I] (i₀ : I) (b : I → ℝ) (hn : ∀ i, 0 ≤ b i) :
    ∃ a : I → ℝ, (∀ i, 0 ≤ a i) ∧ ∑ i, a i = 1 ∧ ∀ i, a i * (∑ j, b j) = b i := by
  by_cases h : ∑ j, b j = 0
  · have hz : ∀ i, b i = 0 := fun i => (sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp h i (mem_univ i)
    refine ⟨Pi.single i₀ 1,fun i => ?_,by simp [Pi.single_apply],fun i => by rw [h,hz,mul_zero]⟩
    simp [Pi.single_apply]; split <;> simp
  exact ⟨fun i => b i / ∑ j, b j,fun i => div_nonneg (hn _) (sum_nonneg fun i _ => hn i),
    by simp only [div_eq_mul_inv,← sum_mul,mul_inv_cancel₀ h],fun i => div_mul_cancel₀ _ h⟩

variable [Fintype V] {A : I → Path V} {p : Path V}

theorem forced {q : Path V} (hp : p.Simple) (hq : q.Simple)
    (hc : ∀ t : Path V, t.nodes <:+: q.nodes → t.source = p.source →
      t.target = p.target → t.source ≠ t.target → t = p)
    {f : Vector V} {r : ℝ} (hf : IsFlow p.source p.target r f)
    (hu : ∀ e, 0 < f e → 0 < q.flow e) : f = r • p.flow := by
  have hh := minimal_of_pieces (P := fun _ : Unit => p) (w := (0 : Vector V))
    (E := {e | 0 < q.flow e}) () (fun {b t} ht h => by
      rcases ht with ⟨rfl,h1,h2,hs⟩ | ⟨_,he⟩
      · have he : t = p := by
          by_cases hn : t.source = t.target
          · exact (Path.same_singleton hs hn).trans ((congrArg Path.last h1).trans
              (Path.same_singleton hp (h1.symm.trans (hn.trans h2))).symm)
          exact hc t (follows_segment hq (Path.simple_proper hs) h hn) h1 h2 hn
        exact .inl (by simp [he])
      exact (Path.no_circuit hq he h).elim) (decompose hf) hu
  simpa using hh

def extend (p : Path V) (A : I → Path V) : Option I → Path V := fun x => Option.elim x p A

variable [Fintype I]

theorem reassign (i₀ : I) (hp : p.Simple) (hs : ∀ i, (A i).Simple)
    (hc : Consistent (extend p A)) (ha : Strong A)
    (G : Option I → Vector V) (hg : Rival (multiflow (extend p A)) G)
    (b : I → ℝ) (hb : ∀ i, 0 ≤ b i) (hsub : ∀ i, b i • p.flow ≤ G (some i))
    (hrest : (1 - ∑ i, b i) • p.flow ≤ G none) : G = multiflow (extend p A) := by
  let r := ∑ i, b i
  let D := G none - (1 - r) • p.flow
  have hd : 0 ≤ D := sub_nonneg.mpr hrest
  have hi : incidence D = r • incidence p.flow := by
    unfold D
    rw [map_sub,map_smul,hg.2.1 none,sub_smul,one_smul]
    change incidence p.flow - (incidence p.flow - _) = _
    abel
  obtain ⟨a,hn,h1,h2⟩ := distribute i₀ b hb
  let H i := G (some i) - b i • p.flow + a i • D
  have he : H = multiflow A := by
    apply strong_implies_rigid ha
    refine ⟨fun i => add_nonneg (sub_nonneg.mpr (hsub i)) (smul_nonneg (hn i) hd),fun i => ?_,?_⟩
    · unfold H
      rw [map_add,map_sub,map_smul,map_smul,hi,smul_smul,h2,hg.2.1,sub_add_cancel]; rfl
    have he := hg.2.2
    rw [Fintype.sum_option,Fintype.sum_option] at he
    change G none + ∑ i, G (some i) = p.flow + ∑ i, multiflow A i at he
    unfold H
    rw [sum_add_distrib,sum_sub_distrib,← sum_smul,← sum_smul,h1,one_smul]
    change (∑ i, G (some i)) - r • p.flow + D = _
    unfold D
    rw [sub_smul,one_smul]
    calc
      _ = (G none + ∑ i, G (some i)) - p.flow := by abel
      _ = _ := by rw [he]; abel
  obtain ⟨j,hj⟩ : ∃ j, 0 < a j := by
    by_contra! h
    have hz := sum_nonpos (s := univ) (fun i _ => h i)
    linarith
  have hD : D = r • p.flow := by
    refine forced hp (hs j) (fun t ht hs ht' hn => hc (some j) none t p ht
      (List.infix_refl _) hs ht' hn) ⟨sum_nonneg (fun i _ => hb i),hd,by rw [hi]; simp⟩ ?_
    intro e he'
    change 0 < multiflow A j e
    rw [← he]
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr (hsub j) e) (mul_pos hj he')
  funext i
  cases i with
  | none =>
    change G none = p.flow
    unfold D at hD
    rw [sub_smul,one_smul] at hD
    exact sub_eq_zero.mp (by convert sub_eq_zero.mpr hD using 1; abel)
  | some i =>
    change G (some i) = multiflow A i
    rw [← he]
    unfold H
    rw [hD,smul_smul,h2,sub_add_cancel]

end UniqueShortestPaths.Reduction

end
noncomputable section
namespace UniqueShortestPaths.Reduction
open Finset
open scoped Classical
variable {I V : Type*} [Fintype V] [Fintype I]
variable {A : I → Path V} {p : Path V}

theorem restore (hp : p.Simple) (hl : p.nodes.length ≤ 2) (hs : ∀ i, (A i).Simple)
    (hc : Consistent (extend p A)) (ha : Strong A) : Strong (extend p A) := by
  have hex : ∀ i, (extend p A i).Simple := by
    rintro (_|i)
    · exact hp
    exact hs i
  by_cases h : ∃ i, p.nodes <:+: (A i).nodes
  · obtain ⟨i,hi⟩ := h
    obtain ⟨E,w,hw⟩ := ha
    refine ⟨E,w,?_⟩
    rintro (_|j)
    · exact Path.Optimal.segment (show (A i).Optimal E w from hw i) hi
    exact hw j
  apply rigid_implies_strong none hex
  intro G hg
  have he := hg.2.2
  rw [Fintype.sum_option,Fintype.sum_option] at he
  change G none + ∑ i, G (some i) = p.flow + ∑ i, (A i).flow at he
  cases isEmpty_or_nonempty I with
  | inl hi =>
    funext i
    cases i with
    | none => change G none = p.flow; simpa using he
    | some i => exact isEmptyElim i
  | inr hi =>
    obtain ⟨i₀⟩ := hi
    cases p with
    | last x =>
      exact reassign i₀ hp hs hc ha G hg (fun _ => 0) (fun _ => le_rfl)
        (fun i => by rw [zero_smul]; exact hg.1 _)
        (by rw [Path.flow,smul_zero]; exact hg.1 _)
    | step x t =>
      cases t with
      | step y t => cases t <;> simp [Path.nodes] at hl
      | last y =>
        have hn : x ≠ y := (Path.simple_proper hp).1
        let e : Arc V := ⟨(x,y),hn⟩
        let p := Path.step x (.last y)
        have ep : p.flow e = 1 := by simp [p,Path.flow,Path.source,edge_apply,e]
        have hz (i : I) : (A i).flow e = 0 := le_antisymm
          (le_of_not_gt fun ht => h ⟨i,Path.arc_segment ht⟩) ((A i).nonneg e)
        have hh (i : Option I) : (G i e) • p.flow ≤ G i := by
          intro d
          by_cases hd : d = e
          · subst d; simp [ep]
          have hd' : d.val ≠ (x,y) := fun h => hd (Subtype.ext h)
          simpa [p,Path.flow,Path.source,edge_apply,hd'] using hg.1 i d
        have hc' := congrFun he e
        simp only [Pi.add_apply,Finset.sum_apply,hz,sum_const_zero,add_zero] at hc'
        have hc1 := hc'.trans ep
        refine reassign i₀ hp hs hc ha G hg (fun i => G (some i) e)
          (fun i => hg.1 _ e) (fun i => hh _) ?_
        rw [← eq_sub_of_add_eq hc1]
        exact hh none

theorem short_iff {P : I → Path V} (hs : ∀ i, (P i).Simple) (hc : Consistent P)
    {S : Set (Path V)} (hS : S ⊆ Set.range P) (h : p ∈ Set.range P)
    (hl : p.nodes.length ≤ 2) :
    SetStrong (insert p S) ↔ SetStrong S := by
  constructor
  · exact fun h => theorem_1_4 h (.subset .refl (Set.subset_insert _ _))
  intro hA
  let _ : Fintype S := ((Set.finite_range P).subset hS).fintype
  let B : S → Path V := Subtype.val
  have hem : Set.range (extend p B) = insert p S := by
    ext q
    constructor
    · rintro ⟨(_|i),rfl⟩
      · exact .inl rfl
      exact .inr i.property
    rintro (rfl|hq)
    · exact ⟨none,rfl⟩
    exact ⟨some ⟨q,hq⟩,rfl⟩
  have reg {q : Path V} (hq : q ∈ Set.range P) : q.Simple := by
    obtain ⟨i,rfl⟩ := hq
    exact hs i
  have hi (i) : extend p B i ∈ Set.range P := by
    cases i with
    | none => exact h
    | some i => exact hS i.property
  rw [← hem,strong_range]
  refine restore (reg h) hl (fun i => reg (hS i.property)) ?_ ?_
  · intro i j
    obtain ⟨k,hk⟩ := hi i
    obtain ⟨l,hl⟩ := hi j
    rw [← hk,← hl]
    exact hc k l
  obtain ⟨E,w,hw⟩ := hA
  exact ⟨E,w,fun i => hw _ i.property⟩

theorem discard_short {P : I → Path V} (hs : ∀ i, (P i).Simple) (hc : Consistent P) :
    Strong P ↔ SetStrong (longOnly (Set.range P)) := by
  rw [← strong_range]
  let S := Set.range P
  let L := longOnly S
  have h : (S \ L).Finite := (Set.finite_range P).subset Set.sdiff_subset
  have aux : ∀ T ⊆ S \ L, T.Finite → (SetStrong (T ∪ L) ↔ SetStrong L) := by
    intro T ht hf
    induction T, hf using Set.Finite.induction_on with
    | empty => simp
    | @insert p T hp hf ih =>
      have hm := ht (Set.mem_insert p T)
      have hn : p.nodes.length ≤ 2 := by
        by_contra! h
        exact hm.2 ⟨hm.1,h⟩
      have ht' := (Set.subset_insert _ _).trans ht
      rw [Set.insert_union,short_iff hs hc (Set.union_subset
        (ht'.trans Set.sdiff_subset) (fun _ h => h.1)) hm.1 hn]
      exact ih ht'
  have eq : S \ L ∪ L = S := Set.sdiff_union_of_subset (fun _ h => h.1)
  simpa only [eq] using aux _ Set.Subset.rfl h

end UniqueShortestPaths.Reduction

end

/-! Fact 2.7. Vertex sets are subsets of a common finite ambient type V
as for Subsystem. The conclusion specifies the surviving vertex set,
so its boundary can be compared directly in the original coordinates. -/
noncomputable section
namespace UniqueShortestPaths
open Finset Reduction
open scoped Classical
variable {V I : Type*} [Fintype V]

structure ReducedOn (S : Set V) (W : Weights V) : Prop where
  nn : 0 ≤ W
  long : ∀ p, 0 < W p → 3 ≤ p.val.nodes.length
  vertices : ∀ v, v ∈ S ↔ ∃ p, 0 < W p ∧ v ∈ p.val.nodes
  separate : Separate W

theorem reducedOn_univ {W : Weights V} : ReducedOn Set.univ W ↔ Reduced W := by
  constructor
  · intro h
    exact ⟨h.nn,h.long,(covered_iff h.nn h.long).mpr fun v =>
      (h.vertices v).mp trivial,h.separate⟩
  intro h
  exact ⟨h.nn,h.long,fun v => iff_of_true trivial
    ((covered_iff h.nn h.long).mp h.covered v),h.separate⟩

variable [Fintype I]

theorem fact_2_7_weights (P : I → Path V) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ S W, ReducedOn S W ∧ boundary W = ∑ i, w i • (P i).boundary := by
  obtain ⟨A,hn,he⟩ := initial P w hw
  obtain ⟨W,hw,hb,hm⟩ := least A hn
  have hs := no_overlap hw (fun Y hy hyb => hm Y hy (hyb.trans hb))
  have hc : Separate (clean W) := by
    unfold Separate
    rw [clean_load,clean_total W Path.ends zero_ends]
    exact hs
  exact ⟨{v | ∃ p, 0 < clean W p ∧ v ∈ p.val.nodes},clean W,
    ⟨clean_nn hw,long hw hs,fun _ => Iff.rfl,hc⟩,(clean_boundary W).trans (hb.trans he)⟩

omit [Fintype V] in
theorem trivial_zero (p : Path V) (h : ¬ 3 ≤ p.nodes.length) : p.boundary = 0 := by
  cases p with
  | last => simp [Path.boundary,Path.source,Path.target,Path.flow]
  | step x q =>
    cases q with
    | last => simp [Path.boundary,Path.source,Path.target,Path.flow]
    | step y q => cases q <;> simp [Path.nodes] at h

theorem fact_2_7_unweighted (P : I → Path V) (hs : ∀ i, (P i).Simple) (hc : Consistent P) :
    ∃ (S : Set V) (Q : {i // 3 ≤ (P i).nodes.length} → Atom V),
      (∀ i, (Q i).val = P i.val) ∧ ReducedOn S (tally Q) ∧
      boundary (tally Q) = ∑ i, (P i).boundary ∧ (Strong P ↔ Strong (paths Q)) := by
  let B i := 3 ≤ (P i).nodes.length
  let Q : {i // B i} → Atom V := fun i => ⟨P i.val,.inl (hs i.val)⟩
  let S := {v | ∃ p, 0 < tally Q p ∧ v ∈ p.val.nodes}
  refine ⟨S,Q,fun _ => rfl,⟨tally_nn Q,?_,fun _ => Iff.rfl,?_⟩,?_,?_⟩
  · intro p hp
    obtain ⟨i,rfl⟩ := tally_pos.mp hp
    exact i.property
  · rw [separate_iff (tally_nn Q)]
    intro p q hp hq e he hd
    obtain ⟨i,rfl⟩ := tally_pos.mp hp
    obtain ⟨j,rfl⟩ := tally_pos.mp hq
    have h : e.val = ((P j.val).source,(P j.val).target) := by
      by_contra hn
      simp [Q,Path.ends,edge_apply,hn] at hd
    have ha : [e.val.1,e.val.2] <:+: (P i.val).nodes := Path.arc_segment he
    rw [h] at ha
    exact no_skip hs hc j.val i.val j.property ha
  · rw [boundary,total_tally,← Fintype.sum_subtype_add_sum_subtype B
      (fun i => (P i).boundary)]
    have hz : ∑ i : {i // ¬ B i}, (P i.val).boundary = 0 :=
      sum_eq_zero fun i _ => trivial_zero _ i.property
    rw [hz,add_zero]
  rw [discard_short hs hc,← strong_range]
  apply iff_of_eq
  apply congrArg SetStrong
  ext q
  constructor
  · rintro ⟨⟨i,rfl⟩,hl⟩
    exact ⟨⟨i,hl⟩,rfl⟩
  rintro ⟨i,rfl⟩
  exact ⟨⟨i.val,rfl⟩,i.property⟩

end UniqueShortestPaths

end
