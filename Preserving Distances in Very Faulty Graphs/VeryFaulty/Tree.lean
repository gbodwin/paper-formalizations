import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Nonnegative real lengths, refined lexicographically by hop count.
A cut-minimum construction works with either directed or undirected edge names. -/
namespace VeryFaulty.Weighted
open Finset
abbrev D := ℝ ×ₗ ℤ
noncomputable def len (r : ℝ) : D := toLex (r,1)
theorem positive {r : ℝ} (h : 0 ≤ r) : 0 < len r := by
  apply Prod.Lex.lt_iff.mpr
  change 0 < r ∨ 0 = r ∧ (0 : ℤ) < 1
  exact h.eq_or_lt.elim (fun e => .inr ⟨e, by decide⟩) .inl

variable {V A : Type}
inductive Route (e : V → V → A) (G : Finset A) (w : A → ℝ) (s : V) : V → D → Prop
  | nil : Route e G w s s 0
  | step {x y : V} {a : D} : Route e G w s x a → e x y ∈ G → Route e G w s y (a + len (w (e x y)))

variable {e : V → V → A} {G H T : Finset A} {w : A → ℝ} {s x y t : V} {a b : D}

theorem Route.join (p : Route e G w s x a) (q : Route e G w x t b) :
    Route e G w s t (a+b) := by
  induction q with
  | nil => simpa
  | step _ he ih => rw [← add_assoc]; exact ih.step he

theorem Route.mono (p : Route e G w s t a) (sub : G ⊆ H) : Route e H w s t a := by
  induction p with
  | nil => exact .nil
  | step _ h ih => exact ih.step (sub h)

theorem Route.nonneg (p : Route e G w s t a) (hw : ∀ i ∈ G, 0 ≤ w i) : 0 ≤ a := by
  induction p with
  | nil => exact le_rfl
  | step _ h ih => exact add_nonneg ih (positive (hw _ h)).le

def Best (e : V → V → A) (G T : Finset A) (w : A → ℝ) (s t : V) (d : D) : Prop :=
  Route e T w s t d ∧ ∀ ⦃b⦄, Route e G w s t b → d ≤ b

def Settled (e : V → V → A) (G T : Finset A) (w : A → ℝ) (s : V) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∃ d, Best e G T w s x d

def Covers (e : V → V → A) (G T : Finset A) (w : A → ℝ) (s : V) : Prop :=
  ∀ ⦃t a⦄, Route e G w s t a → ∃ d, Best e G T w s t d

theorem first_exit {S : Finset V} (hs : s ∈ S) (p : Route e G w s t a)
    (ht : t ∉ S) (hw : ∀ i ∈ G, 0 ≤ w i) :
    ∃ u ∈ S, ∃ v ∉ S, e u v ∈ G ∧ ∃ b, Route e G w s u b ∧ b + len (w (e u v)) ≤ a := by
  induction p with
  | nil => exact (ht hs).elim
  | @step u v b q h ih =>
    by_cases hu : u ∈ S
    · exact ⟨u,hu,v,ht,h,b,q,le_rfl⟩
    obtain ⟨x,hx,y,hy,g,d,r,l⟩ := ih hu
    exact ⟨x,hx,y,hy,g,d,r,l.trans (le_add_of_nonneg_right (positive (hw _ h)).le)⟩

variable [Fintype V]

theorem finish (hw : ∀ i ∈ G, 0 ≤ w i) (S : Finset V) (hs : s ∈ S)
    (T : Finset A) (ht : T ⊆ G) (hc : T.card < S.card) (st : Settled e G T w s S) :
    ∃ H ⊆ G, H.card < Fintype.card V ∧ Covers e G H w s := by
  classical
  induction S using Finset.strongDownwardInductionOn (n := Fintype.card V) generalizing T with
  | H S ih _ =>
    let cut := (univ : Finset (V × V)).filter fun z =>
      z.1 ∈ S ∧ z.2 ∉ S ∧ e z.1 z.2 ∈ G
    by_cases hcut : cut.Nonempty
    · let d : V → D := fun x => if hx : x ∈ S then (st x hx).choose else 0
      have opt (x) (hx : x ∈ S) : Best e G T w s x (d x) := by
        simpa only [d,dite_eq_left hx] using (st x hx).choose_spec
      obtain ⟨⟨u,v⟩,huv,hmin⟩ := cut.exists_min_image
        (fun z => d z.1 + len (w (e z.1 z.2))) hcut
      obtain ⟨hu,hv,hg⟩ := (mem_filter.mp huv).2
      change u ∈ S at hu
      change v ∉ S at hv
      change e u v ∈ G at hg
      refine ih (t₂ := insert v S) (card_le_univ _) (ssubset_insert hv)
        (mem_insert_of_mem hs) (insert (e u v) T) (insert_subset hg ht) ?_ ?_
      · rw [card_insert_of_notMem hv]
        exact lt_of_le_of_lt (card_insert_le _ _) (Nat.succ_lt_succ hc)
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · refine ⟨_,((opt u hu).1.mono (subset_insert _ _)).step (mem_insert_self _ _),?_⟩
        intro b p
        obtain ⟨x,hx,y,hy,hxy,a,q,hq⟩ := first_exit hs p hv hw
        exact (hmin (x,y) (mem_filter.mpr ⟨mem_univ _,hx,hy,hxy⟩)).trans
          ((add_le_add_left ((opt x hx).2 q) _).trans hq)
      · exact ⟨_,(opt z hz).1.mono (subset_insert _ _),(opt z hz).2⟩
    · refine ⟨T,ht,hc.trans_le (card_le_univ _),?_⟩
      intro t a p
      apply st
      by_contra ht'
      obtain ⟨x,hx,y,hy,hxy,_⟩ := first_exit hs p ht' hw
      exact hcut ⟨(x,y),mem_filter.mpr ⟨mem_univ _,hx,hy,hxy⟩⟩
  | _ => exact card_le_univ _

theorem tree (e : V → V → A) (G : Finset A) (w : A → ℝ) (hw : ∀ i ∈ G, 0 ≤ w i) (s : V) :
    ∃ T ⊆ G, T.card < Fintype.card V ∧ Covers e G T w s := by
  classical
  refine finish hw {s} (mem_singleton_self _) ∅ (empty_subset _) (by simp) ?_
  intro x hx
  obtain rfl := mem_singleton.mp hx
  exact ⟨0,.nil,fun _ p => p.nonneg hw⟩

theorem shortest (hw : ∀ i ∈ G, 0 ≤ w i) (p : Route e G w s t a) :
    ∃ d, Best e G G w s t d := by
  obtain ⟨T,sub,_,ht⟩ := tree e G w hw s
  obtain ⟨d,q,hq⟩ := ht p
  exact ⟨d,q.mono sub,hq⟩

/-- Only the real component is part of the distance specification. -/
def Within (e : V → V → A) (G : Finset A) (w : A → ℝ) (s t : V) (r : ℝ) : Prop :=
  ∃ a, Route e G w s t a ∧ (ofLex a).1 ≤ r

def FT [DecidableEq A] (e : V → V → A) (G H : Finset A) (w : A → ℝ)
    (P : Finset (V × V)) (f : ℕ) : Prop :=
  H ⊆ G ∧ ∀ ⦃F : Finset A⦄, F ⊆ G → F.card ≤ f →
  ∀ ⦃s t⦄, (s,t) ∈ P → ∀ r, Within e (H \ F) w s t r ↔ Within e (G \ F) w s t r

theorem project {a b : D} (h : a ≤ b) : (ofLex a).1 ≤ (ofLex b).1 :=
  (Prod.Lex.le_iff.mp h).elim (fun h => h.le) (fun h => h.1.le)

end VeryFaulty.Weighted
