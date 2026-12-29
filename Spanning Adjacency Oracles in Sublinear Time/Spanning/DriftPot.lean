import Spanning.OutHolm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Spanning.Out.Drift
open Finset Classical
variable {n : ℕ} {G H K : Graph (Vertex n)} {v w : Vertex n}

def Separate (H : Graph (Vertex n)) (S : Finset (Vertex n)) :=
  ∀ x ∈ S, ∀ y ∈ S, Reach H x y → x = y

def weight (G : Graph (Vertex n)) (S : Finset (Vertex n)) :=
  ∑ x ∈ S, (nb G x).card

theorem optimal (G H : Graph (Vertex n)) :
    ∃ S, Separate H S ∧ ∀ T, Separate H T → weight G T ≤ weight G S := by
  let F := univ.filter (Separate H)
  have e : ∅ ∈ F := mem_filter.mpr ⟨mem_univ _,by simp [Separate]⟩
  obtain ⟨S,h,a⟩ := exists_max_image F (weight G) ⟨_,e⟩
  exact ⟨S,(mem_filter.mp h).2,fun T k => a T (mem_filter.mpr ⟨mem_univ _,k⟩)⟩

noncomputable def reps (G H : Graph (Vertex n)) := (optimal G H).choose
noncomputable def pot (G H : Graph (Vertex n)) := weight G (reps G H)

theorem optimal_spec (G H : Graph (Vertex n)) :
    Separate H (reps G H) ∧ ∀ T, Separate H T → weight G T ≤ pot G H :=
  (optimal G H).choose_spec

theorem sep_sub {S : Finset (Vertex n)} (a : Separate K S) (h : H ⊆ K) :
    Separate H S := fun x hx y hy r => a x hx y hy (r.mono h)

theorem anti (G : Graph (Vertex n)) (h : H ⊆ K) : pot G K ≤ pot G H :=
  (optimal_spec G H).2 _ (sep_sub (optimal_spec G K).1 h)

theorem add_rep (h : H ⊆ K) (free : ∀ a ∈ reps G K, ¬Reach H v a) :
    pot G K + (nb G v).card ≤ pot G H := by
  let S := reps G K
  have ne : v ∉ S := fun m => free _ m (.refl ..)
  have s : Separate H (insert v S) := by
    intro x hx y hy r
    rcases mem_insert.mp hx with rfl|mx <;> rcases mem_insert.mp hy with rfl|my
    · rfl
    · exact (free _ my r).elim
    · exact (free _ mx r.symm).elim
    · exact sep_sub (optimal_spec G K).1 h x mx y my r
  have a := (optimal_spec G H).2 _ s
  rw [weight,sum_insert ne,add_comm] at a
  exact a

theorem loss (h : H ⊆ K) (miss : ¬Reach H v w) (hit : Reach K v w)
    (le : (nb G v).card ≤ (nb G w).card) :
    pot G K + (nb G v).card ≤ pot G H := by
  by_cases q : ∀ x ∈ reps G K, ¬Reach H v x
  · exact add_rep h q
  push Not at q
  obtain ⟨x,hx,a⟩ := q
  apply (Nat.add_le_add_left le _).trans
  apply add_rep h
  intro y hy b
  have k := (optimal_spec G K).1 x hx y hy
    ((a.mono h).symm.trans (hit.trans (b.mono h)))
  subst y
  exact miss (a.trans b.symm)

end Spanning.Out.Drift
