import PathDiscrepancy.Pulse
import Mathlib.Data.Finset.Max
/-! Finite tie breaking for undirected simple paths. Each stage preserves
all previous strict comparisons, symmetry and positivity on graph edges.
The adjacency relation is unchanged. -/
namespace PathDiscrepancy.Ordered
open Finset
variable {V R : Type*} [DecidableEq V] [Fintype V]
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {a : V → V → Prop} {w d f : V → V → R}

structure Refines (a : V → V → Prop) (w d : V → V → R) : Prop where
  pos : ∀ x y, a x y → 0 < d x y
  sym : ∀ x y, d x y = d y x
  strict : ∀ p q : List V, p.Nodup → q.Nodup → cost w p < cost w q → cost d p < cost d q

omit [DecidableEq V] [Fintype V] [IsStrictOrderedRing R] in
theorem Refines.comp (hd : Refines a w d) (hf : Refines a d f) : Refines a w f :=
  ⟨hf.pos,hf.sym,fun p q hp hq h => hf.strict p q hp hq (hd.strict p q hp hq h)⟩

omit [DecidableEq V] [Fintype V] [IsStrictOrderedRing R] in
theorem Refines.ne (hd : Refines a w d) {p q : List V} (hp : p.Nodup) (hq : q.Nodup)
    (ne : cost w p ≠ cost w q) : cost d p ≠ cost d q := by
  rcases lt_or_gt_of_ne ne with h|h
  · exact (hd.strict p q hp hq h).ne
  · exact (hd.strict q p hq hp h).ne'

omit [DecidableEq V] [Fintype V] [IsStrictOrderedRing R] in
theorem Refines.keep (hd : Refines a w d) {x y : V} {p : List V}
    (h : uniqueSimple a w x y p) : uniqueSimple a d x y p :=
  ⟨h.1,h.2.1,fun q hq nq ne => hd.strict p q h.2.1 nq (h.2.2 q hq nq ne)⟩

omit [DecidableEq V] in
theorem length_bound {q : List V} (nq : q.Nodup) : q.length ≤ Fintype.card V := by
  classical
  simpa only [List.toFinset_card_of_nodup nq] using card_le_univ q.toFinset

theorem one_tie (hd : Refines a w d) (u v : V) :
    ∃ f, Refines a d f ∧ ∀ p q : List V, cost d p = cost d q →
      cost (pulse R u v) p ≠ cost (pulse R u v) q → cost f p ≠ cost f q := by
  obtain ⟨c,hc,h⟩ := scale_exists d
  refine ⟨fun x y => c * d x y + pulse R u v x y,⟨?_,?_,?_⟩,?_⟩
  · intro x y xy
    apply add_pos_of_pos_of_nonneg (mul_pos hc (hd.pos x y xy))
    unfold pulse
    split <;> simp
  · intro x y
    rw [hd.sym x y,pulse_symm (R := R) u v x y]
  · intro p q np nq hlt
    have len : q.length ≤ Fintype.card (V × Bool) := by
      rw [Fintype.card_prod,Fintype.card_bool]
      have := length_bound nq
      omega
    rw [cost_add,cost_add]
    exact (add_le_add_right (pulse_range u v p).2 _).trans_lt
      ((h p q np len hlt (fun _ => 1) (fun _ => le_rfl)).trans_le
        (le_add_of_nonneg_right (pulse_range u v q).1))
  · intro p q eq diff
    rw [cost_add,cost_add,cost_scale,cost_scale,eq]
    exact fun same => diff (add_left_cancel same)

def distinctPaths (p q : List V) : Prop :=
  p.Nodup ∧ q.Nodup ∧ p.head? = q.head? ∧ p ≠ q

omit [Fintype V] [LinearOrder R] [IsStrictOrderedRing R] in
theorem different_pulse (R : Type*) [Field R] {p q : List V} (h : distinctPaths p q) :
    ∃ u v, cost (pulse R u v) p ≠ cost (pulse R u v) q := by
  obtain ⟨np,nq,eq,ne⟩ := h
  cases p with
  | nil => cases q <;> simp_all
  | cons x p =>
    cases q with
    | nil => simp at eq
    | cons y q =>
      have e : x = y := Option.some.inj eq
      subst y
      exact distinguish R x p q np nq (fun e => ne (congrArg _ e))

theorem refine_many (pos : ∀ x y, a x y → 0 < w x y) (sym : ∀ x y, w x y = w y x)
    (A : Finset (List V × List V)) :
    ∃ d, Refines a w d ∧ ∀ e ∈ A, distinctPaths e.1 e.2 → cost d e.1 ≠ cost d e.2 := by
  induction A using Finset.induction_on with
  | empty => exact ⟨w,⟨pos,sym,fun _ _ _ _ h => h⟩,by simp⟩
  | @insert e A _ ih =>
    obtain ⟨d,hd,h⟩ := ih
    by_cases tied : distinctPaths e.1 e.2 ∧ cost d e.1 = cost d e.2
    · obtain ⟨u,v,diff⟩ := different_pulse R tied.1
      obtain ⟨f,hf,hnew⟩ := one_tie hd u v
      refine ⟨f,hd.comp hf,?_⟩
      intro i hi good
      rcases mem_insert.mp hi with rfl | mem
      · exact hnew _ _ tied.2 diff
      exact hf.ne good.1 good.2.1 (h i mem good)
    · refine ⟨d,hd,?_⟩
      intro i hi good
      rcases mem_insert.mp hi with rfl | mem
      · exact fun eq => tied ⟨good,eq⟩
      exact h i mem good

/-- Connectedness only requires one walk per pair. The output table uses the
same graph and keeps every previously unique simple shortest path. -/
theorem tie_break (pos : ∀ x y, a x y → 0 < w x y) (sym : ∀ x y, w x y = w y x)
    (connected : ∀ x y, ∃ p, route a x y p) :
    ∃ d, Refines a w d ∧ ∃ table : V → V → List V,
      (∀ x y, uniqueSimple a d x y (table x y)) ∧
      (∀ x y p, uniqueSimple a w x y p → table x y = p) := by
  classical
  let W := words V (Fintype.card V)
  have mem : ∀ p : List V, p.Nodup → p ∈ W := fun p h => words_mem p _ (length_bound h)
  obtain ⟨d,hd,sep⟩ := refine_many pos sym (W ×ˢ W)
  have existence : ∀ x y, ∃ p, uniqueSimple a d x y p := by
    intro x y
    obtain ⟨r,hr⟩ := connected x y
    obtain ⟨b,hb,nb,_⟩ := erase (fun x y e => (pos x y e).le) hr
    let T := W.filter (fun p => route a x y p ∧ p.Nodup)
    have non : T.Nonempty := ⟨b,mem_filter.mpr ⟨mem _ nb,hb,nb⟩⟩
    obtain ⟨p,hp,minim⟩ := exists_min_image T (cost d) non
    obtain ⟨_,rp,np⟩ := mem_filter.mp hp
    refine ⟨p,rp,np,fun q rq nq ne => ?_⟩
    have hne := sep (p,q) (mem_product.mpr ⟨mem p np,mem q nq⟩)
      ⟨np,nq,rp.1.trans rq.1.symm,Ne.symm ne⟩
    exact lt_of_le_of_ne (minim _ (mem_filter.mpr ⟨mem _ nq,rq,nq⟩)) hne
  choose table ht using existence
  refine ⟨d,hd,table,ht,?_⟩
  intro x y p hp
  by_contra ne
  exact lt_asymm ((hd.keep hp).2.2 _ (ht x y).1 (ht x y).2.1 ne)
    ((ht x y).2.2 _ hp.1 hp.2.1 (Ne.symm ne))

end PathDiscrepancy.Ordered
