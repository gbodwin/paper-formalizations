import Matching
noncomputable section
namespace Conventions
open Notes Finset SparseNotes
open scoped Classical
def once (S T : Finset Bool) : ℝ :=
  if (true ∈ S ∧ false ∈ T) ∨ (false ∈ S ∧ true ∈ T) then 1 else 0

theorem overlap (P : Parts Bool) (c : Pair Bool → ℝ) :
    ¬ ∀ S T, |once S T - estimate P c S T| < 1/12 * (Fintype.card Bool:ℝ)^2 := by
  intro h
  have split : estimate P c univ univ =
      estimate P c {false} univ + estimate P c {true} univ := by
    unfold estimate
    rw [← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    have parts : (p.1 ∩ univ).card = (p.1 ∩ {false}).card + (p.1 ∩ {true}).card := by
      clear hp; revert p; decide
    rw [← add_mul, ← mul_add, ← Nat.cast_add]; congr 2; rw [Nat.cast_inj]; convert parts using 4 <;> congr 1 <;> apply Subsingleton.elim
  have h₁ := h {false} univ
  have h₂ := h {true} univ
  have h₃ := h univ univ
  rw [split] at h₃
  norm_num [once,abs_lt] at h₁ h₂ h₃
  linarith

abbrev W := Fin 4
def G : SimpleGraph W where
  Adj x y := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)
  symm := ⟨by grind⟩
  loopless := ⟨by decide⟩
def U : Finset W := {0}
def Z : Finset W := {1,2,3}
def parts : Parts W := {U,Z}

theorem partition : Partition parts := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro a ha b hb hn
    simp only [SetLike.mem_coe,parts,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> first | contradiction | decide
  · unfold parts Z U; decide
  unfold parts Z U; decide

theorem entry (x y : W) : adj G x y = if (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) then 1 else 0 := by
  rw [adj,SimpleGraph.adjMatrix_apply]
  have h : G.Adj x y ↔ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) := Iff.rfl
  simp only [h]

theorem edge : G.edgeFinset.card = 1 := by
  have h := count G
  have h' : rect (adj G) univ univ = 2 := by
    have hm : (univ : Finset W) = {0,1,2,3} := by decide
    rw [hm]
    norm_num [rect,filter_insert,filter_singleton,entry]
  rw [h] at h'
  exact_mod_cast (show (G.edgeFinset.card:ℝ) = 1 by linarith)

theorem lower (p : Pair W) (hp : p = (U,Z) ∨ p = (Z,U)) : 2/3 ≤ disc (adj G) p := by
  obtain ⟨c,hc⟩ := minimum (adj G) p
  rcases hp with rfl|rfl
  · have h := Density.bound (adj G) (p:=(U,Z)) (q:=(U,{1})) (by decide) (by decide) c
    have j := Density.bound (adj G) (p:=(U,Z)) (q:=(U,{2,3})) (by decide) (by decide) c
    rw [← hc]
    norm_num [err,rect,U,filter_insert,filter_singleton,entry,abs_le] at h j
    linarith! [le_abs_self c]
  have h := Density.bound (adj G) (p:=(Z,U)) (q:=({1},U)) (by decide) (by decide) c
  have j := Density.bound (adj G) (p:=(Z,U)) (q:=({2,3},U)) (by decide) (by decide) c
  rw [← hc]
  norm_num [err,rect,U,filter_insert,filter_singleton,entry,abs_le] at h j
  linarith! [le_abs_self c]

theorem one_edge : (G.edgeFinset.card:ℝ) < total (adj G) parts := by
  have h : ({(U,Z),(Z,U)} : Finset (Pair W)) ⊆ parts ×ˢ parts := by unfold parts; decide
  refine lt_of_lt_of_le ?_ (sum_le_sum_of_subset_of_nonneg h (f:=disc (adj G))
    (fun p _ _ => disc_nn _ _))
  rw [edge,sum_insert (by decide),sum_singleton]
  push_cast
  linarith [lower _ (Or.inl rfl),lower _ (Or.inr rfl)]
end Conventions
