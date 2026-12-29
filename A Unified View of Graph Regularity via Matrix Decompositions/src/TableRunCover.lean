import TableRunBuild
open Finset
namespace GraphRegularity.TableRun
open GraphRegularity.Dynamic
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}

/-- Lift the original bucket-error argument to the actual ordered lists.
Discarded representatives need only have the same key. -/
theorem cover (w : V → ℚ) {d : V → ℝ} (hw : ∀ i, (w i:ℝ) = d i)
    (hd : ∀ i, 0 < d i) (C : Fin r → Cut V) (D : ℕ)
    (t : Dynamic.Tree V) (ht : Valid t) (S : Finset V) :
    ∃ T ∈ (build w C D t).1, T.card = (S ∩ nodes t).card ∧
    ∀ i, D * |(∑ v ∈ T, g d C i v) - ∑ v ∈ S ∩ nodes t, g d C i v| ≤
      height t * ∑ v ∈ nodes t, g d C i v := by
  let g := Dynamic.g d C
  have hg (i v) : 0 ≤ g i v := (g_bound hd C i v).1
  induction t with
  | leaf v =>
    refine ⟨S ∩ nodes (.leaf v),?_,rfl,fun i => by simp [height]⟩
    by_cases h : v ∈ S <;> simp [nodes,build,h]
  | fork l r hl hr =>
    obtain ⟨vl,vr,dis⟩ := ht
    obtain ⟨X,hx,hcx,ex⟩ := hl vl
    obtain ⟨Y,hy,hcy,ey⟩ := hr vr
    have sx := sound w C D l X hx
    have sy := sound w C D r Y hy
    have ds : Disjoint X Y := dis.mono sx sy
    have dt : Disjoint (S ∩ nodes l) (S ∩ nodes r) :=
      dis.mono inter_subset_right inter_subset_right
    obtain ⟨T,hT,hcode⟩ := covers_join w C D hw hx hy
    refine ⟨T,hT,?_,fun i => ?_⟩
    · have hc : T.card = (X ∪ Y).card := congrArg (fun p => p.1.val) hcode
      rw [hc,← labels_eq,labels,labels_eq,labels_eq,inter_union_distrib_left,card_union_of_disjoint ds,
        card_union_of_disjoint dt,hcx,hcy]
    · let U := nodes l ∪ nodes r
      have hM : 0 ≤ ∑ v ∈ U, g i v := sum_nonneg fun v _ => hg i v
      have bounds (Z : Finset V) (hz : Z ⊆ U) :
          0 ≤ (∑ v ∈ Z, g i v) ∧ (∑ v ∈ Z, g i v) ≤ ∑ v ∈ U,g i v :=
        ⟨sum_nonneg fun v _ => hg i v,
          sum_le_sum_of_subset_of_nonneg hz fun v _ _ => hg i v⟩
      have sub := sound w C D (.fork l r) T hT
      rw [← labels_eq,labels,labels_eq,labels_eq] at sub
      have hz := bucket_close D hM (bounds T sub)
        (bounds (X ∪ Y) (union_subset_union sx sy)) (congrFun (congrArg Prod.snd hcode) i)
      unfold U at hz
      rw [sum_union ds,sum_union dis] at hz
      rw [← labels_eq,labels,labels_eq,labels_eq,inter_union_distrib_left,sum_union dt,sum_union dis,height,Nat.cast_add,Nat.cast_one]
      have hxl := mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (le_max_left (height l) (height r)) : (height l:ℝ) ≤ _)
        (sum_nonneg (s := nodes l) fun v _ => hg i v)
      have hyr := mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (le_max_right (height l) (height r)) : (height r:ℝ) ≤ _)
        (sum_nonneg (s := nodes r) fun v _ => hg i v)
      have tri (a b c e f : ℝ) : |a - (e+f)| ≤ |a - (b+c)| + (|b-e| + |c-f|) := by
        convert (abs_sub_le a (b+c) (e+f)).trans (add_le_add le_rfl
          (show |b+c-(e+f)| ≤ |b-e|+|c-f| by
            rw [show b+c-(e+f) = b-e+(c-f) by ring]; exact abs_add_le _ _)) using 1
      apply (mul_le_mul_of_nonneg_left (tri _ (∑ v ∈ X,g i v) (∑ v ∈ Y,g i v) _ _)
        (Nat.cast_nonneg D)).trans
      linarith only [hz,ex i,ey i,hxl,hyr]

theorem close (w : V → ℚ) {d : V → ℝ} (hw : ∀ i, (w i:ℝ) = d i) (hd : ∀ i, 0 < d i)
    (t : Dynamic.Tree V) (hv : Valid t) (hu : nodes t = univ)
    (C : Fin r → Cut V) (c : Fin r → ℝ) (H : Mat V) {τ W : ℝ}
    (he : ∀ p, H p = ∑ i, if inside (C i) p then c i else 0)
    {D : ℕ} (hD : 0 < D) (prec : 2 * r * (height t : ℝ) * W ≤ D * τ)
    (hc : ∀ i, |c i| * (part d C univ (i,true) * part d C univ (i,false)) ≤ W) (S : Finset V) :
    ∃ T ∈ (build w C D t).1, T.card = S.card ∧
      |Dynamic.score (full d H) T - Dynamic.score (full d H) S| ≤ τ := by
  obtain ⟨T,hT,hcard,err⟩ := cover w hw hd C D t hv S
  rw [hu,inter_univ] at hcard
  simp only [hu,inter_univ] at err
  refine ⟨T,hT,hcard,?_⟩
  let : DecidableEq V := fun _ _ => Classical.propDecidable _
  have hcpl (i) : D * |part d C Tᶜ i - part d C Sᶜ i| ≤ height t * part d C univ i := by
    have hh : part d C Tᶜ i - part d C Sᶜ i = -(part d C T i - part d C S i) := by
      unfold part
      linarith only [sum_compl_add_sum T (g d C i),sum_compl_add_sum S (g d C i)]
    rw [hh,abs_neg]
    exact err i
  have hp : (0:ℝ) < D := by exact_mod_cast hD
  apply le_of_mul_le_mul_left _ hp
  rw [score_eq d C c H he T,score_eq d C c H he S,← sum_sub_distrib]
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hp.le).trans
  rw [mul_sum]
  apply le_trans (b := ∑ _ : Fin r, 2 * (height t:ℝ) * W)
  · apply sum_le_sum
    intro i _
    exact bilinear hp.le (Nat.cast_nonneg _) (part_total hd C T _) (part_total hd C Sᶜ _)
      (err _) (hcpl _) (hc i)
  · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    linarith only [prec]

end GraphRegularity.TableRun
