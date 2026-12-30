import Hierarchy.Prune
set_option autoImplicit false
namespace Hierarchy.Upper
open scoped Classical
open Fintype
noncomputable section
variable {V : Type} [Fintype V] {G : Graph V} {γ : ℕ}

theorem cluster (h : Girth G γ) (hg : 0 < γ) (hn : 0 < card V)
    {a : ℝ} (ha : 1 ≤ a) :
    ∃ (A : Finset V) (E : Edges V), (A.card:ℝ) ≤ card V / a^γ ∧
      (E.card:ℝ) ≤ (7+2*γ : ℝ)*(card V*a) ∧ Local G (subgraph G E) A 1 0 γ := by
  have ha' : 0 < a := by linarith
  let t := ⌈a⌉₊
  have ht : a ≤ t := Nat.le_ceil _
  have ht' : 0 < t := Nat.ceil_pos.mpr ha'
  have hz : 0 < (card V:ℝ)*a^γ := by positivity
  obtain ⟨A,_,ca,b,_⟩ := pick G Finset.univ (u := card V) (v := card V / a^γ) (w := 1)
    (by simp) hz (by push_cast;field_simp)
  rw [Finset.coe_univ,mul_one] at b
  have budget : (pairs G Set.univ A).card ≤ card V*t^γ := by
    have e := (Nat.cast_le (α := ℝ)).mpr b
    have r := (e.trans (Nat.floor_le hz.le)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha'.le ht γ)
        (by positivity : (0:ℝ) ≤ card V))
    exact_mod_cast r
  obtain ⟨D,cD,g⟩ := forest G A
  let E := D ∪ loose G A γ Finset.univ
  have f : Forest G (subgraph G E) A := g.enlarge Finset.subset_union_left
  refine ⟨A,E,ca,?_,?_⟩
  · have c := prune h hg A budget ht' Finset.univ
    rw [Finset.card_univ] at c
    have e := (Nat.cast_le (α := ℝ)).mpr ((Finset.card_union_le D _).trans (Nat.add_le_add cD c))
    push_cast at e
    have u : (t:ℝ) < a+1 := Nat.ceil_lt_add_one ha'.le
    linarith only [e,mul_le_mul_of_nonneg_left u.le (by positivity : 0 ≤ (card V:ℝ)),
      mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (card V:ℝ)),
      mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (γ:ℝ)*card V)]
  · have access (x y : V) (adj : G.adj x y) (e : ¬(subgraph G E).adj x y) :
        Access (subgraph G E) A γ x := by
      by_cases p : Access G A γ x
      · obtain ⟨v,hv,q⟩ := p
        exact f x v _ hv q
      exact (e ⟨adj,Or.inl (Finset.mem_union_right _ (loose_mem.mpr
        ⟨⟨Finset.mem_univ _,Finset.mem_univ _⟩,adj,p⟩))⟩).elim
    intro x y n p l
    obtain ⟨u,rfl,rfl,w⟩ := line p
    rcases Nat.eq_zero_or_pos n with h|h
    · subst n; exact Or.inl (.refl _ _)
    · have : n = 1 := by omega
      subst n
      have a := w 0 (by decide)
      by_cases e : (subgraph G E).adj (u 0) (u 1)
      · exact Or.inl (AdjNear e)
      exact Or.inr ⟨access _ _ a e,access _ _ (G.symm a) (fun b => e ((subgraph G E).symm b))⟩
end
end Hierarchy.Upper
