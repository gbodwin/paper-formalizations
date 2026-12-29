import Spanning.Centers

/-! Simultaneous center coverage over an arbitrary finite family of degree
scales, with no assumption that every vertex has the same degree. -/
namespace Spanning.Color
open Finset
variable {I V A : Type} [Fintype I] [DecidableEq I] [DecidableEq A]
  [Fintype V] [DecidableEq V]

def slice (E B : I → Finset A) (i : I) : Finset (I → A) :=
  Fintype.piFinset fun t => if t = i then B i else E t

omit [DecidableEq A] in
theorem slice_card (E B : I → Finset A) (i : I) :
    (slice E B i).card = (B i).card * ∏ t ∈ univ.erase i, (E t).card := by
  rw [slice,Fintype.card_piFinset,← mul_prod_erase _ _ (mem_univ i)]
  simp only [ite_true]
  congr 1
  apply prod_congr rfl
  intro t ht
  simp [(mem_erase.mp ht).1]

theorem simultaneous (E B : I → Finset A) {q n : ℕ}
    (bounds : ∀ i, q * (B i).card ≤ n * (E i).card) :
    q * (univ.biUnion (slice E B)).card ≤
      Fintype.card I * (n * (Fintype.piFinset E).card) := by
  rw [← card_univ]
  apply finite_union
  intro i hi
  rw [slice_card,Fintype.card_piFinset,← mul_prod_erase _ _ hi,← mul_assoc,← mul_assoc]
  exact Nat.mul_le_mul_right _ (bounds i)

variable {G : Graph V} {F : Finset ℕ} {w : V → ℕ} {v : V}

theorem absence (h : ∀ x ∈ hood G v, w x ∈ F) : assign G F w v = none := by
  have hv := h v (by simp [hood])
  rw [assign,ite_eq_right (not_not.mpr hv)]
  cases eq : pick G F w v univ.toList with
  | none => rfl
  | some u =>
    obtain ⟨a,b⟩ := pick_some eq
    exact False.elim (a (h u (mem_filter.mpr ⟨mem_univ _,.inr b⟩)))

/-- Whether clustering succeeds is unchanged by any full scan order. -/
theorem arbitrary_order (xs : List V) (all : ∀ v, v ∈ xs) (h : assign G F w v ≠ none)
    (notCenter : w v ∈ F) : pick G F w v xs ≠ none := by
  intro missed
  apply h
  apply absence
  intro x hx
  rcases (mem_filter.mp hx).2 with rfl|e
  · exact notCenter
  · exact pick_none missed x (all x) e

def targets (G : Graph V) (ell : ℕ) :=
  univ.filter fun v => ell ≤ (hood G v).card

noncomputable def failure (G : Graph V) (ell : I → ℕ) (s : ℕ) :=
  univ.biUnion (slice (fun i => words V (range (ell i)))
    (fun i => unclustered G (targets G (ell i)) (ell i) s))

/-- Claims 4.4 and 5.1. At each positive lower scale ell, sample every
vertex independently with probability min(1,s/ell). Use s=c ceil(log₂ n).
The bound holds simultaneously for all scales, including the closed
neighborhood boundary case where degree alone is one less than ell. -/
theorem all_scales (G : Graph V) (ell : I → ℕ) {s : ℕ} (sp : 0 < s) :
    2^s * (failure G ell s).card ≤ Fintype.card I *
      (Fintype.card V * (Fintype.piFinset (fun i => words V (range (ell i)))).card) := by
  apply simultaneous
  intro i
  have high : ∀ v ∈ targets G (ell i), ell i*s ≤ (hood G v).card*s :=
    fun _ h => Nat.mul_le_mul_right _ (mem_filter.mp h).2
  exact (threshold G _ _ _ _ sp high).trans (Nat.mul_le_mul_right _ (card_le_univ _))

theorem outside {ell : I → ℕ} {s : ℕ} {u : I → V → ℕ}
    (legal : u ∈ Fintype.piFinset (fun i => words V (range (ell i))))
    (good : u ∉ failure G ell s) (i : I) (high : ell i ≤ (hood G v).card) :
    assign G (range (ell i-s)) (u i) v ≠ none := by
  intro bad
  apply good
  refine mem_biUnion.mpr ⟨i,mem_univ _,Fintype.mem_piFinset.mpr ?_⟩
  intro t
  by_cases eq : t = i
  · subst t
    rw [ite_eq_left rfl]
    exact mem_filter.mpr ⟨Fintype.mem_piFinset.mp legal i,v,
      mem_filter.mpr ⟨mem_univ _,high⟩,bad⟩
  · rw [ite_eq_right eq]
    exact Fintype.mem_piFinset.mp legal t

end Spanning.Color
