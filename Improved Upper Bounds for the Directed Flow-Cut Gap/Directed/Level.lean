import Directed.Thin
namespace Directed.Witness
open Finset
variable {V K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {G : V → V → Prop} {a b : V} {w d : V → K}

structure Label (G : V → V → Prop) (w d : V → K) (a b : V) : Prop where
  lo : ∀ x, 0 ≤ d x
  hi : ∀ x, d x ≤ 1
  edge : ∀ x y, G x y → d y ≤ d x + w x
  first : ∀ y, G a y → d y ≤ 0
  last : 1 ≤ d b
  ne : a ≠ b

/-- A clipped shortest-path potential. The artificial option of cost 1 also
covers unreachable vertices. Endpoints are never charged as internal nodes. -/
theorem label_exists [Fintype V] (hw : ∀ x, 0 ≤ w x) (hf : Far G w a b) :
    ∃ d, Label G w d a b := by
  classical
  let paths (y : V) := univ.filter fun S => Can G S a y
  let cost (S : Finset V) := ∑ x ∈ S, w x
  let vals (y : V) := insert (1:K) ((paths y).image cost)
  have ho (y : V) : (1:K) ∈ vals y := mem_insert_self _ _
  let d := fun y => (vals y).min' ⟨_,ho y⟩
  have hi (y) : d y ≤ 1 := min'_le _ _ (ho y)
  have hd (y) (S : Finset V) (hs : Can G S a y) : d y ≤ cost S :=
    min'_le _ _ (mem_insert_of_mem (mem_image_of_mem cost (mem_filter.mpr ⟨mem_univ _,hs⟩)))
  have spec (y) : d y = 1 ∨ ∃ S, Can G S a y ∧ d y = cost S := by
    have h : d y ∈ vals y := min'_mem _ _
    rcases mem_insert.mp h with h | h
    · exact .inl h
    obtain ⟨S,hs,e⟩ := mem_image.mp h
    exact .inr ⟨S,(mem_filter.mp hs).2,e.symm⟩
  refine ⟨d,?_,hi,?_,?_,?_,?_⟩
  · intro x
    rcases spec x with h | ⟨S,_,h⟩
    · exact zero_le_one.trans_eq h.symm
    · exact (sum_nonneg (s := S) fun i _ => hw i).trans_eq h.symm
  · intro x y e
    rcases spec x with h | ⟨S,hs,h⟩
    · exact (hi y).trans (h.symm.trans_le (le_add_of_nonneg_right (hw x)))
    have hc := hd y (insert x S) ((hs.mono (subset_insert _ _)).join
      (mem_insert_self _ _) (.edge e))
    rw [h]
    refine hc.trans ?_
    unfold cost
    by_cases hx : x ∈ S
    · rw [insert_eq_of_mem hx]
      exact le_add_of_nonneg_right (hw x)
    · rw [sum_insert hx,add_comm]
  · intro y e
    simpa [cost] using hd y ∅ (.edge e)
  · rcases spec b with h | ⟨S,hs,h⟩
    · exact h.ge
    · exact (hf _ hs).trans_eq h.symm
  · rintro rfl
    simpa using (show (1:K) ≤ 0 by simpa using hf ∅ (.refl a)) |>.not_gt zero_lt_one

theorem Label.progress (h : Label G w d a b) (hw : ∀ x, 0 ≤ w x)
    {l : List V} (hp : Trace G a b l) : Progress d w 0 l := by
  have aux : ∀ x t, Trace G x b t → Progress d w (d x + w x) t := by
    intro x t ht
    induction t generalizing x with
    | nil =>
      rw [Progress]
      cases ht with
      | stay => exact h.last.trans (le_add_of_nonneg_right (hw _))
      | edge e => exact h.last.trans (h.edge _ _ e)
    | cons y t ih =>
      cases ht with
      | step e hy => exact ⟨h.edge _ _ e,ih _ hy⟩
  cases hp with
  | stay => exact (h.ne rfl).elim
  | edge e => exact (zero_lt_one.not_ge (h.last.trans (h.first _ e))).elim
  | step e hy => exact ⟨h.first _ e,aux _ _ hy⟩

def Slice (w d : V → K) (t : K) (x : V) := d x ≤ t ∧ t < d x + w x
def gain (d : V → K) (x y : V) := max 0 (d y - d x)

omit [IsStrictOrderedRing K] in
theorem separate {S : Finset V} (hedge : ∀ x y, G x y → d y ≤ d x + w x)
    {t : K} (hc : Can G S a b) (ha : d a ≤ t) (hb : t < d b) :
    Slice w d t a ∨ ∃ x ∈ S, Slice w d t x := by
  induction hc with
  | refl => exact (hb.not_ge ha).elim
  | edge e => exact .inl ⟨ha,hb.trans_le (hedge _ _ e)⟩
  | @step u v z e hv _ ih =>
    rcases lt_or_ge t (d v) with h | h
    · exact .inl ⟨ha,h.trans_le (hedge _ _ e)⟩
    exact .inr ((ih h hb).elim (fun sl => ⟨v,hv,sl⟩) id)

omit [IsStrictOrderedRing K] in
theorem level_cut (h : Label G w d a b) {t : K} (ht : 0 ≤ t) (ht' : t < 1)
    {S : Finset V} (hc : Can G S a b) : ∃ x ∈ S, Slice w d t x := by
  cases hc with
  | refl => exact (h.ne rfl).elim
  | edge e => exact (ht'.not_ge (h.last.trans ((h.first _ e).trans ht))).elim
  | step e hx tail =>
    exact (separate h.edge tail ((h.first _ e).trans ht) (ht'.trans_le h.last)).elim
      (fun sl => ⟨_,hx,sl⟩) id
end Directed.Witness
