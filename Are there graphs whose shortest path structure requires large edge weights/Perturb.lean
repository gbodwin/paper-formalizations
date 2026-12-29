import Ties
import Unique
import Mathlib.Data.Fintype.Sigma

/- A symmetric perturbation for simple paths. This module is downstream
of the path definitions and is never imported by a numbered proof. -/
noncomputable section
set_option autoImplicit false
namespace BBW.Ties

variable {V : Type} {E : V → V → Prop} {x y : V}
open Classical in
def mark (a b : V) : Weight V :=
  fun u v => if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then 1 else 0

theorem mark_symm (a b : V) : rev (mark a b) = mark a b := by
  funext u v
  simp only [rev,mark]
  split <;> split
  · rfl
  · rename_i ht hf
    exact (hf (ht.elim (fun p => .inr p.symm) (fun p => .inl p.symm))).elim
  · rename_i hf ht
    exact (hf (ht.elim (fun p => .inr p.symm) (fun p => .inl p.symm))).elim
  · rfl

theorem absent (a b : V) (q : Walk E x y) (ha : a ∉ q.nodes) :
    q.cost (mark a b) = 0 := by
  induction q with
  | nil => rfl
  | @cons u v z e q ih =>
    have hm : a ≠ u ∧ a ∉ q.nodes := by simpa [Walk.nodes] using ha
    have hn : v ≠ a := fun eq => hm.2 (eq ▸ q.head_mem)
    rw [Walk.cost,ih hm.2]
    simp [mark,Ne.symm hm.1,hn]

/-- The first differing outgoing edges distinguish the two paths.
Neither tail can revisit the divergence vertex, even in reverse. -/
theorem distinguish (p q : Walk E x y) (hp : p.nodes.Nodup) (hq : q.nodes.Nodup)
    (ne : p ≠ q) : ∃ a b, p.cost (mark a b) ≠ q.cost (mark a b) := by
  induction p with
  | nil => exact (ne (q.loop hq).symm).elim
  | @cons u v z e p ih =>
    cases q with
    | nil => exact (ne ((Walk.cons e p).loop hp)).elim
    | @cons _ w _ f q =>
      obtain ⟨hu,sp⟩ := List.nodup_cons.mp hp
      obtain ⟨hw,sq⟩ := List.nodup_cons.mp hq
      by_cases eq : v = w
      · subst w
        obtain ⟨a,b,h⟩ := ih q sp sq (fun he => ne (congrArg (Walk.cons e) he))
        exact ⟨a,b,by rw [Walk.cost,Walk.cost]; exact fun t => h (add_left_cancel t)⟩
      · have huv : u ≠ v := fun t => hu (t.symm ▸ p.head_mem)
        refine ⟨u,v,?_⟩
        rw [Walk.cost,Walk.cost,absent u v p hu,absent u v q hw]
        simp [mark,Ne.symm eq,huv]

abbrev Pair (E : V → V → Prop) := Σ x y, Path E x y × Path E x y

def diff (w : Weight V) (t : Pair E) : ℝ :=
  t.2.2.1.val.cost w - t.2.2.2.val.cost w

def adjust (w d : Weight V) (s : ℝ) : Weight V := fun a b => w a b + s * d a b

theorem adjusted (w d : Weight V) (s : ℝ) (p : Walk E x y) :
    p.cost (adjust w d s) = p.cost w + s * p.cost d := by
  induction p with
  | nil => simp [Walk.cost]
  | cons _ _ ih =>
    rw [Walk.cost,Walk.cost,Walk.cost,ih]
    unfold adjust
    ring

theorem diff_adjust (w d : Weight V) (s : ℝ) (t : Pair E) :
    diff (adjust w d s) t = diff w t + s * diff d t := by
  unfold diff
  rw [adjusted,adjusted]
  ring

def Refines (E : V → V → Prop) (g h : Weight V) :=
  ∀ ⦃a b⦄ (p q : Path E a b), p.val.cost g < q.val.cost g → p.val.cost h < q.val.cost h

theorem small (u v : ℝ) :
    ∃ t : ℝ, 0 < t ∧ ∀ s, 0 < s → s ≤ t → u < 0 → u + s*v < 0 := by
  by_cases h : u < 0 ∧ 0 < v
  · obtain ⟨hu,hv⟩ := h
    refine ⟨(-u/2)/v,div_pos (by linarith) hv,?_⟩
    intro s _ hs _
    linarith [(le_div_iff₀ hv).mp hs]
  · refine ⟨1,zero_lt_one,?_⟩
    intro s hp _ hu
    have hn : v ≤ 0 := le_of_not_gt (fun hv => h ⟨hu,hv⟩)
    exact add_neg_of_neg_of_nonpos hu (mul_nonpos_of_nonneg_of_nonpos hp.le hn)

theorem together (g d : Weight V) (F : Finset (Pair E)) :
    ∃ t : ℝ, 0 < t ∧ ∀ s, 0 < s → s ≤ t →
      ∀ r ∈ F, diff g r < 0 → diff (adjust g d s) r < 0 := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,by simp⟩
  | @insert a S _ ih =>
    obtain ⟨u,hu,h⟩ := ih
    obtain ⟨v,hv,k⟩ := small (diff g a) (diff d a)
    refine ⟨min u v,lt_min hu hv,?_⟩
    intro s hp hs r hr hd
    rcases Finset.mem_insert.mp hr with rfl|hr
    · rw [diff_adjust]
      exact k s hp (le_trans hs (min_le_right _ _)) hd
    · exact h s hp (le_trans hs (min_le_left _ _)) r hr hd

variable [Fintype V]

@[instance_reducible] def pathCount (E : V → V → Prop) (u v : V) : Fintype (Path E u v) := by
  classical
  let enc (p : Path E u v) : {l : List V // l.Nodup} := ⟨p.val.nodes,p.property⟩
  exact Fintype.ofInjective enc (fun _ _ h => Subtype.ext
    (Walk.ext _ _ (congrArg Subtype.val h)))

local instance paths (u v : V) : Fintype (Path E u v) := pathCount E u v

theorem choose_step (E : V → V → Prop) (w d : Weight V) :
    ∃ s : ℝ, 0 < s ∧ Refines E w (adjust w d s) := by
  classical
  obtain ⟨t,ht,h⟩ := together w d (Finset.univ : Finset (Pair E))
  refine ⟨t,ht,?_⟩
  intro a b p q l
  exact sub_neg.mp (h t ht le_rfl ⟨a,b,p,q⟩ (Finset.mem_univ _) (sub_neg.mpr l))

omit [Fintype V] in
theorem Refines.protect {g h : Weight V} (f : Refines E g h)
    (p q : Path E x y) (ne : p.val.cost g ≠ q.val.cost g) :
    p.val.cost h ≠ q.val.cost h := by
  rcases lt_or_gt_of_ne ne with h|h
  · exact (f p q h).ne
  · exact (f q p h).ne'

def Separated (w : Weight V) (r : Pair E) :=
  r.2.2.1 ≠ r.2.2.2 → diff w r ≠ 0

theorem splitAll {g : Weight V} (sym : rev g = g) (F : Finset (Pair E)) :
    ∃ w : Weight V, rev w = w ∧ (∀ a b, g a b ≤ w a b) ∧ Refines E g w ∧
      ∀ r ∈ F, Separated w r := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨g,sym,fun _ _ => le_rfl,fun _ _ _ _ h => h,by simp⟩
  | @insert r S _ ih =>
    obtain ⟨w,sw,lo,f,sep⟩ := ih
    by_cases done : Separated w r
    · exact ⟨w,sw,lo,f,fun t ht => (Finset.mem_insert.mp ht).elim
        (fun e => e.symm ▸ done) (sep t)⟩
    unfold Separated at done
    have hne : r.2.2.1 ≠ r.2.2.2 := fun he => done (fun h => (h he).elim)
    have eq : diff w r = 0 := by by_contra h; exact done (fun _ => h)
    obtain ⟨a,b,markNe⟩ := distinguish _ _ r.2.2.1.property r.2.2.2.property
      (fun h => hne (Subtype.ext h))
    obtain ⟨s,pos,step⟩ := choose_step E w (mark a b)
    refine ⟨adjust w (mark a b) s,?_,?_,fun _ _ p q h => step p q (f p q h),?_⟩
    · funext u v
      change rev w u v + s * rev (mark a b) u v = _
      rw [sw,mark_symm]; rfl
    · intro u v
      have mm : 0 ≤ mark a b u v := by unfold mark; split <;> simp
      exact (lo u v).trans (le_add_of_nonneg_right (mul_nonneg pos.le mm))
    · intro t ht ne
      rcases Finset.mem_insert.mp ht with h | h
      · subst t
        rw [diff_adjust,eq,zero_add]
        exact mul_ne_zero pos.ne' (sub_ne_zero.mpr markNe)
      · exact sub_ne_zero.mpr (step.protect t.2.2.1 t.2.2.2 (sub_ne_zero.mp (sep t h ne)))

/-- Perturb symmetrically, preserving all strict comparisons between paths
of the same ordered endpoints. All former ties between distinct paths split. -/
theorem perturb {g : Weight V} (pos : Positive E g) (sym : rev g = g) :
    ∃ w : Weight V, Positive E w ∧ rev w = w ∧ (∀ a b, g a b ≤ w a b) ∧
      Refines E g w ∧ Preserves E g w ∧
      ∀ ⦃a b⦄ (p q : Path E a b), p.val.cost w = q.val.cost w → p = q := by
  obtain ⟨w,sw,lo,f,sep⟩ := splitAll sym (Finset.univ : Finset (Pair E))
  refine ⟨w,fun _ _ e => (pos e).trans_le (lo _ _),sw,lo,f,?_,?_⟩
  · intro a b p sh q
    exact le_of_not_gt (fun h => (f q p h).not_ge (sh q))
  · intro a b p q eq
    by_contra ne
    exact sep ⟨a,b,p,q⟩ (Finset.mem_univ _) ne (sub_eq_zero.mpr eq)

/-- A directed-to-undirected implication for each fixed symmetric support.
The directed hypothesis is universal over positive weightings. The conclusion
requires only the implication of Definition 1.2 for the original input. -/
theorem reduction {g : Weight V} {A : ℝ} (pos : Positive E g)
    (sym : ∀ u v, E u v → E v u) (gsym : rev g = g)
    (directed : ∀ w : Weight V, Positive E w →
      ∃ h : Weight V, Positive E h ∧ Preserves E w h ∧
      ∀ ⦃a b c d⦄, E a b → E c d → h a b ≤ A * h c d) :
    ∃ k : Weight V, rev k = k ∧ Positive E k ∧ Preserves E g k ∧
      ∀ ⦃a b c d⦄, E a b → E c d → k a b ≤ A * k c d := by
  obtain ⟨w,pw,sw,_,_,pg,un⟩ := perturb pos gsym
  obtain ⟨h,phpos,ph,bh⟩ := directed w pw
  have pu : Preserves E w (combine h) :=
    repaired sym sw (fun _ _ p q s t => un p q (le_antisymm (s q) (t p))) ph
  refine ⟨combine h,?_,?_,fun _ _ p sp => pg p (pu p sp),?_⟩
  · funext u v; exact add_comm _ _
  · intro u v e
    exact add_pos (phpos e) (phpos (sym u v e))
  · intro a b c d e f
    exact pair_bound sym bh e f

/-- Nonempty-support quotient version of the same black-box reduction. -/
theorem corrected3 {g : Weight V} {A : ℝ} (pos : Positive E g)
    (sym : ∀ u v, E u v → E v u) (gsym : rev g = g)
    (directed : ∀ w : Weight V, Positive E w →
      ∃ h : Weight V, Preserves E w h ∧ ∃ r, Aspect E h r ∧ r ≤ A) :
    ∃ k : Weight V, rev k = k ∧ Preserves E g k ∧ ∃ r, Aspect E k r ∧ r ≤ A := by
  have box (w : Weight V) (pw : Positive E w) :
      ∃ h : Weight V, Positive E h ∧ Preserves E w h ∧
      ∀ ⦃a b c d⦄, E a b → E c d → h a b ≤ A * h c d := by
    obtain ⟨h,ph,_,⟨hp,m,M,lo,hi,rfl⟩,bound⟩ := directed w pw
    refine ⟨h,hp,ph,?_⟩
    intro a b c d e f
    obtain ⟨x,y,t,rfl⟩ := lo.1
    have bm := (div_le_iff₀ (hp t)).mp bound
    have ha : 0 ≤ A := (div_pos ((hp e).trans_le (hi.2 e)) (hp t)).le.trans bound
    exact (hi.2 e).trans (bm.trans (mul_le_mul_of_nonneg_left (lo.2 f) ha))
  obtain ⟨k,sk,pk,pg,bk⟩ := reduction pos sym gsym box
  obtain ⟨h,_,_,⟨_,_,_,lo,_,_⟩,_⟩ := directed g pos
  obtain ⟨a,b,e,_⟩ := lo.1
  obtain ⟨r,ar⟩ := aspect_exists ⟨a,b,e⟩ pk
  refine ⟨k,sk,pg,r,ar,?_⟩
  obtain ⟨_,_,_,⟨⟨u,v,f,rfl⟩,_⟩,⟨⟨i,j,t,rfl⟩,_⟩,rfl⟩ := ar
  exact (div_le_iff₀ (pk f)).mpr (bk t f)

end BBW.Ties
