import Directed.EdgeGuarantee
namespace Directed.Price
open Finset Edge
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {g : Graph V E} {w : E → ℝ}

theorem oneCut (nn : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1) {i : E} (pay : 0 < w i) :
    Edge.Cuts g w {i} := by
  intro a b far S path
  refine ⟨i,?_,mem_singleton_self _⟩
  by_contra no
  have h := sum_le_sum_of_subset_of_nonneg (subset_univ (insert i S)) (fun j _ _ => nn j)
  rw [sum_insert no,total] at h
  linarith [far S path]

theorem gap_one (nn : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1) (c : E → ℝ) :
    ∃ X, Edge.Cuts g w X ∧ ∑ i ∈ X, c i ≤ ∑ i, c i*w i := by
  classical
  let S := univ.filter (fun i => 0 < w i)
  have pos : S.Nonempty := by
    by_contra no
    have z : ∑ i, w i = 0 := sum_eq_zero (fun i _ => le_antisymm
      (le_of_not_gt (fun p => no ⟨i,mem_filter.mpr ⟨mem_univ _,p⟩⟩)) (nn i))
    linarith
  obtain ⟨i,m,l⟩ := exists_min_image S c pos
  refine ⟨_,oneCut nn total (mem_filter.mp m).2,?_⟩
  rw [sum_singleton]
  calc
    _ = ∑ j, c i*w j := by rw [← mul_sum,total,mul_one]
    _ ≤ _ := by
      apply sum_le_sum
      intro j _
      rcases (nn j).eq_or_lt with h|h
      · rw [← h,mul_zero,mul_zero]
      exact mul_le_mul_of_nonneg_right (l _ (mem_filter.mpr ⟨mem_univ _,h⟩)) h.le

abbrev I := Fin 3
variable {n : ℕ}
def path (hn : 4 ≤ n) : Graph (Fin n) I :=
  ⟨fun e => ⟨e.val,by omega⟩,fun e => ⟨e.val+1,by omega⟩⟩
def start (hn : 4 ≤ n) : Fin n := ⟨0,by omega⟩
def stop (hn : 4 ≤ n) : Fin n := ⟨3,by omega⟩

theorem through (hn : 4 ≤ n) {S : Finset I} {a b : Fin n}
    (walk : Walk (path hn) S a b) (i : I) (lo : a.val ≤ i.val) (hi : i.val < b.val) :
    i ∈ S := by
  unfold Walk at walk
  induction walk with
  | refl => omega
  | edge e =>
    obtain ⟨j,h,rfl,rfl⟩ := e
    simp only [path] at lo hi
    exact (show j = i from Fin.ext (by omega)) ▸ h
  | @step x v y edge _ _ ih =>
    obtain ⟨j,h,rfl,rfl⟩ := edge
    simp only [path] at lo ih
    rcases eq_or_ne j i with rfl|e
    · exact h
    exact ih (Nat.lt_of_le_of_ne lo (fun q => e (Fin.ext q))) hi

theorem used (hn : 4 ≤ n) {u : I → ℝ} (total : ∑ i, u i = 1)
    {X} (h : Edge.Cuts (path hn) u X) : X.Nonempty := by
  have far : Edge.Far (path hn) u (start hn) (stop hn) := by
    intro S w
    have e : S = univ := eq_univ_of_forall (fun i => through hn w i (Nat.zero_le _) i.isLt)
    rw [e,total]
  have p : Walk (path hn) univ (start hn) (stop hn) :=
    .step (v:=⟨1,by omega⟩) ⟨0,mem_univ _,rfl,rfl⟩ (mem_univ _)
      (.step (v:=⟨2,by omega⟩) ⟨1,mem_univ _,rfl,rfl⟩ (mem_univ _)
        (.edge ⟨2,mem_univ _,rfl,rfl⟩))
  obtain ⟨i,_,m⟩ := h _ _ far _ p
  exact ⟨i,m⟩

theorem cheapest (hn : 4 ≤ n) {u c : I → ℝ} (pos : ∀ i, 0 < u i) (total : ∑ i, u i = 1)
    (price : ∀ i, 0 < c i) {X} (min : X ∈ Edge.solve (path hn) c u) :
    ∃ i, X = {i} ∧ ∀ j, c i ≤ c j := by
  obtain ⟨cut,low⟩ := Edge.solve_spec.mp min
  obtain ⟨i,m⟩ := used hn total cut
  have h (j : I) : ∑ e ∈ X, c e ≤ c j := by
    simpa using low _ (oneCut (fun a => (pos a).le) total (pos j))
  have e : X = {i} := by
    by_contra ne
    have z : (X.erase i).Nonempty := by
      by_contra no
      apply ne
      have t := insert_erase m
      rw [not_nonempty_iff_eq_empty.mp no] at t
      exact t.symm
    have t := sum_pos (fun j _ => price j) z
    linarith [sum_erase_add X c m,h i]
  exact ⟨i,e,fun j => by simpa [e] using h j⟩
end Directed.Price
