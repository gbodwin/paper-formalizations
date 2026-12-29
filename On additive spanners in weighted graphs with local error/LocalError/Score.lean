import LocalError.Improvement
import Mathlib.Algebra.BigOperators.Ring.Finset

noncomputable section
namespace LocalError.Network
open SimpleGraph Finset
open scoped Classical
variable {V : Type} {N : Network V} {H K : Finset (Sym2 V)}
  {a x : V} {ε W U : ℝ} {L : ℕ}

def levels (N : Network V) (H : Finset (Sym2 V)) (L : ℕ) (ε W : ℝ) (a x : V) : Finset ℕ :=
  (range (L+1)).filter (fun i => N.Close H a x (i * (ε*W/2)))

theorem levels_mono (N : Network V) (inc : H ⊆ K) (L : ℕ) (he : 0 ≤ ε) (hw : W ≤ U)
    (a x : V) : N.levels H L ε W a x ⊆ N.levels K L ε U a x := by
  intro i hi
  obtain ⟨hr,h⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hr,fun p => ((h p).mono inc).weaken ?_⟩
  gcongr

theorem gain (inc : H ⊆ K) (he : 0 ≤ ε) (hw : 0 ≤ W) (hl : 8 ≤ L*ε)
    (hc : N.Close K a x (4*W)) (hd : N.Drop H K a x (ε*W/2)) :
    (N.levels H L ε W a x).card + 1 ≤ (N.levels K L ε W a x).card := by
  let δ := ε*W/2
  have hex : ∃ i : ℕ, N.Close K a x (i * δ) := by
    refine ⟨L,fun p => (hc p).weaken ?_⟩
    unfold δ
    linarith [mul_le_mul_of_nonneg_right hl hw]
  have hm : Nat.find hex ≤ L := by
    apply Nat.find_min'
    intro p
    apply (hc p).weaken
    unfold δ
    linarith [mul_le_mul_of_nonneg_right hl hw]
  have hnew : Nat.find hex ∈ N.levels K L ε W a x :=
    mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.find_spec hex⟩
  apply card_lt_card
  refine ⟨levels_mono N inc L he le_rfl a x,fun h => ?_⟩
  have hold := (mem_filter.mp (h hnew)).2
  obtain ⟨r,⟨q,hu,hq⟩,hn⟩ := hd
  have hgt (p : N.G.Walk a x) : r + δ < N.cost p + (Nat.find hex : ℝ) * δ := by
    by_contra! hle
    exact hn ((hold p).weaken hle)
  have hδ : 0 ≤ δ := by unfold δ; positivity
  cases eq : Nat.find hex with
  | zero =>
    have hq' := hgt q
    rw [eq,Nat.cast_zero,zero_mul] at hq'
    linarith
  | succ k =>
    apply Nat.find_min hex (m := k) (by omega)
    intro p
    refine ⟨q,hu,?_⟩
    have h := hgt p
    rw [eq,Nat.cast_succ] at h
    linarith

variable [Fintype V]
def score (N : Network V) (H : Finset (Sym2 V)) (L : ℕ) (ε W : ℝ) : ℕ :=
  ∑ x : V, ∑ a : V, (N.levels H L ε W a x).card

theorem score_bound (N : Network V) (H : Finset (Sym2 V)) (L : ℕ) (ε W : ℝ) :
    N.score H L ε W ≤ Fintype.card V * (Fintype.card V * (L+1)) := by
  have h (a x : V) : (N.levels H L ε W a x).card ≤ L+1 :=
    (card_filter_le _ _).trans (by simp)
  simpa [score] using sum_le_sum (s := univ) (fun x _ =>
    sum_le_sum (s := univ) (fun a _ => h a x))

theorem score_mono (N : Network V) (inc : H ⊆ K) (L : ℕ) (he : 0 ≤ ε) (hw : W ≤ U) :
    N.score H L ε W ≤ N.score K L ε U :=
  sum_le_sum (fun x _ => sum_le_sum (fun a _ => card_le_card (levels_mono N inc L he hw a x)))

private theorem sum_gain (A : Finset V) (f g : V → ℕ) (c : ℕ)
    (h : ∀ v, f v ≤ g v) (hA : ∀ v ∈ A, f v + c ≤ g v) :
    (∑ v, f v) + A.card*c ≤ ∑ v, g v := by
  have he : A.card*c = ∑ v : V, if v ∈ A then c else 0 := by rw [← sum_filter]; simp
  rw [he,← sum_add_distrib]
  apply sum_le_sum
  intro v _
  split
  · exact hA v ‹_›
  simpa using h v

theorem score_gain (inc : H ⊆ K) (he : 0 ≤ ε) (hw : 0 ≤ W) (hl : 8 ≤ L*ε)
    (X : Finset V) (u : ℕ)
    (h : ∀ x ∈ X, ∃ A : Finset V, u ≤ A.card ∧
      ∀ a ∈ A, N.Close K a x (4*W) ∧ N.Drop H K a x (ε*W/2)) :
    N.score H L ε W + X.card*u ≤ N.score K L ε W := by
  have lc (x a : V) := card_le_card (levels_mono N inc L he (le_refl W) a x)
  apply sum_gain X _ _ _ (fun x => sum_le_sum (fun a _ => lc x a))
  intro x hx
  obtain ⟨A,hA,ha⟩ := h x hx
  have h' := sum_gain A _ _ 1 (lc x) (fun a hmem =>
    gain inc he hw hl (ha a hmem).1 (ha a hmem).2)
  rw [Nat.mul_one] at h'
  exact (Nat.add_le_add_left hA _).trans h'

end LocalError.Network
