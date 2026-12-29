import DynamicSpanners.Metric
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Prod.Lex

namespace DynamicSpanners
open Finset

theorem unionBound {I A : Type*} [DecidableEq A] (s : Finset I) (f : I → Finset A) (b : ℕ)
    (h : ∀ i ∈ s, (f i).card ≤ b) : (s.biUnion f).card ≤ s.card * b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [biUnion_insert, card_insert_of_notMem hi, Nat.succ_mul, Nat.add_comm]
    exact (card_union_le _ _).trans (Nat.add_le_add (h i (mem_insert_self ..))
      (ih fun j hj => h j (mem_insert_of_mem hj)))

variable {V : Type*} [LinearOrder V]

def first (d : ℕ) (s : Finset V) := (s.sort.take d).toFinset

theorem first_sub (d : ℕ) (s : Finset V) : first d s ⊆ s := by
  intro x hx
  exact (mem_sort _).mp (List.mem_of_mem_take (List.mem_toFinset.mp hx))

theorem first_size (d : ℕ) (s : Finset V) : (first d s).card = min d s.card := by
  unfold first
  rw [List.toFinset_card_of_nodup ((s.sort_nodup (· ≤ ·)).take (i := d)), List.length_take, length_sort]

theorem first_all {s : Finset V} {d : ℕ} (h : s.card ≤ d) : first d s = s :=
  eq_of_subset_of_card_le (first_sub ..) (by rw [first_size, min_eq_right h])

theorem earlier {s : Finset V} {d : ℕ} {x y : V} (hx : x ∈ first d s) (hy : y ∈ s)
    (ho : y ∉ first d s) : x < y := by
  have h := s.sortedLT_sort.pairwise
  rw [← List.take_append_drop d (s.sort (· ≤ ·)), List.pairwise_append] at h
  apply h.2.2 x (List.mem_toFinset.mp hx) y
  have m : y ∈ s.sort (· ≤ ·) := (mem_sort _).mpr hy
  rw [← List.take_append_drop d (s.sort (· ≤ ·)), List.mem_append] at m
  exact m.resolve_left (fun e => ho (List.mem_toFinset.mpr e))

/-- Adding keys can evict old entries, but never promotes a previously excluded key. -/
theorem first_new {s t : Finset V} (st : s ⊆ t) (d : ℕ) :
    first d t \ first d s ⊆ t \ s := by
  intro x hx
  obtain ⟨xt, xs⟩ := mem_sdiff.mp hx
  refine mem_sdiff.mpr ⟨first_sub _ _ xt, fun xold => ?_⟩
  have sub : first d s ⊆ first d t := by
    intro y ys
    by_contra yt
    exact (lt_asymm (earlier ys xold xs)) (earlier xt (st (first_sub _ _ ys)) yt)
  have big : d < s.card := lt_of_not_ge fun h => xs ((first_all h).symm ▸ xold)
  have eq := eq_of_subset_of_card_le sub (by
    rw [first_size, first_size, min_eq_left big.le]
    exact min_le_left ..)
  exact xs (eq.symm ▸ xt)

theorem first_delta {s t : Finset V} (st : s ⊆ t) (d : ℕ) :
    (first d t \ first d s).card ≤ (t \ s).card ∧
    (first d s \ first d t).card ≤ (t \ s).card := by
  have h := card_le_card (first_new st d)
  refine ⟨h, le_trans (card_sdiff_le_card_sdiff_iff.mpr ?_) h⟩
  rw [first_size, first_size]
  exact min_le_min_left _ (card_le_card st)

end DynamicSpanners
