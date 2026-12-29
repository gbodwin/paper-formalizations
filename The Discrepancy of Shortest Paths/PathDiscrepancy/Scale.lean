import PathDiscrepancy.Erase
import Mathlib.Algebra.Order.Field.Basic

/-! A single public scaling works for every designated increasing path and
every choice of internal prices in [0,1]. The scaling is independent of the data. -/
namespace PathDiscrepancy.Ordered
open Finset
variable {V : Type*} [DecidableEq V] [Fintype V]

def words (V : Type*) [DecidableEq V] [Fintype V] : ℕ → Finset (List V)
  | 0 => {[]}
  | n+1 => insert [] ((univ ×ˢ words V n).image fun e => e.1 :: e.2)

theorem words_mem (p : List V) (n : ℕ) (h : p.length ≤ n) : p ∈ words V n := by
  induction n generalizing p with
  | zero => simp [words, List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h)]
  | succ n ih =>
    rw [words]
    cases p with
    | nil => exact mem_insert_self _ _
    | cons x p =>
      refine mem_insert_of_mem (mem_image.mpr ⟨(x,p),mem_product.mpr ⟨mem_univ _,?_⟩,rfl⟩)
      exact ih p (Nat.le_of_succ_le_succ h)

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem above_all {I : Type*} (A : Finset I) (f : I → R) :
    ∃ c : R, 0 < c ∧ ∀ i ∈ A, f i < c := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,by simp⟩
  | @insert i A _ ih =>
    obtain ⟨c,hc,h⟩ := ih
    refine ⟨max c (f i + 1),hc.trans_le (le_max_left _ _),?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl | mem
    · exact (lt_add_one _).trans_le (le_max_right _ _)
    · exact (h j mem).trans_le (le_max_left _ _)

omit [DecidableEq V] [Fintype V] [LinearOrder R] [IsStrictOrderedRing R] in
theorem cost_scale (c : R) (w : V → V → R) (p : List V) :
    cost (fun x y => c * w x y) p = c * cost w p := by
  induction p using List.twoStepInduction with
  | nil => simp [cost]
  | singleton => simp [cost]
  | cons_cons u v b _ ih =>
    rw [cost,ih v,show cost w (u::v::b) = w u v + cost w (v::b) from rfl,mul_add]

omit [DecidableEq V] [Fintype V] in
theorem internal_budget {z : V → R} (hz : ∀ x, z x ≤ 1) (p : List V) :
    (p.map z).sum ≤ (p.length : R) := by
  induction p with
  | nil => simp
  | cons x t ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_comm]
    exact add_le_add ih (hz x)

theorem scale_exists (w : V → V → R) :
    ∃ c : R, 0 < c ∧ ∀ (p q : List V), p.Nodup → q.length ≤ Fintype.card (V × Bool) →
      cost w p < cost w q → ∀ (z : V → R), (∀ x, z x ≤ 1) →
      cost (fun x y => c * w x y) p + (p.map z).sum < cost (fun x y => c * w x y) q := by
  obtain ⟨c,pos,h⟩ := above_all
    (words V (Fintype.card V) ×ˢ words V (Fintype.card (V × Bool)))
    (fun e => (e.1.length : R) / (cost w e.2 - cost w e.1))
  refine ⟨c,pos,?_⟩
  intro p q nd len lt z hz
  have hp := card_le_univ p.toFinset
  rw [List.toFinset_card_of_nodup nd] at hp
  have bound : (p.length : R) / (cost w q - cost w p) < c :=
    h (p,q) (mem_product.mpr ⟨words_mem _ _ hp,words_mem _ _ len⟩)
  have room := (div_lt_iff₀ (sub_pos.mpr lt)).mp bound
  rw [cost_scale,cost_scale]
  linarith [internal_budget hz p]

/-- The base graph contains increasing connectors and their reverses. An
arbitrary number of designated pairs may share the same scaling. -/
theorem ordered_split (G : Finset (V × V)) (l : V → ℕ) (w : V → V → R)
    (pos : ∀ x y, baseAdj G l x y → 0 < w x y) :
    ∃ c : R, 0 < c ∧ ∀ (S : Finset V) (z : V → R), (∀ x, 0 ≤ z x) → (∀ x, z x ≤ 1) →
      ∀ (s t : V) (p : List V), p.toFinset ⊆ S → along G l p →
      uniqueSimple (baseAdj G l) w s t p →
      uniqueSimple (adj (splitEdges S G l)) (price (fun x y => c * w x y) z)
        (s,false) (t,true) (lift p) := by
  obtain ⟨c,hc,h⟩ := scale_exists w
  refine ⟨c,hc,?_⟩
  intro S z nn one s t p sub inc uniq
  refine split_unique nn uniq.1.1 uniq.1.2.1 sub uniq.2.1 inc ?_
  intro q hq len diff
  exact h _ _ uniq.2.1 len (unique_walk pos uniq hq diff) z one

end PathDiscrepancy.Ordered
