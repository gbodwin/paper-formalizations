import Balance13
set_option autoImplicit false
open Hierarchy Hierarchy.Upper Hierarchy.Upper.Promote Finset
open scoped Classical
noncomputable section
namespace Base513
variable {V : Type} {G S : Graph V} {B : Set V} {γ : ℕ}

/-- A single choice for all scales. Unreachable pivot sets impose no
condition. Every reachable pivot selected here is nearest in the input. -/
def Valid (G S : Graph V) (B : Set V) (γ : ℕ) : Prop :=
  ∃ p : V → V,
    (∀ x m, Access G B m x → p x ∈ B ∧ Near S x (p x) m) ∧
    ∀ x y n ℓ, Shortest G x y n → n ≤ ℓ →
      Near S x y (n+6*γ) ∨ (p x ∈ B ∧ Near S x (p x) (ℓ+3*γ))

theorem access (stage : Walk13.Stage G S B γ) (h : Forest G S B) : Valid G S B γ := by
  have sel (x : V) : ∃ v, ∀ m, Access G B m x → v ∈ B ∧ Near S x v m := by
    by_cases a : ∃ m, Access G B m x
    · obtain ⟨c,hc,hg⟩ := Nat.find_spec a
      obtain ⟨v,hv,hs⟩ := h x c _ hc hg
      exact ⟨v,fun _ hm => ⟨hv,hs.weaken (Nat.find_min' a hm)⟩⟩
    · exact ⟨x,fun _ hm => (a ⟨_,hm⟩).elim⟩
  choose p hp using sel
  refine ⟨p,hp,?_⟩
  intro x y n ℓ w hn
  exact (stage x y n w.1).imp_right fun g => hp x _ (g.1.more (by omega))

variable [Fintype V] {q r : ℝ}

def Result (G : Graph V) (E : Finset V → Edges V) (γ : ℕ) (q r cost : ℝ) : Prop :=
  ∃ F : Finset V → Finset V → Edges V,
    (∀ A B, Disjoint (F A B) (E A) ∧ (∀ e ∈ F A B, G.adj e.1 e.2) ∧
      Valid G (subgraph G (E A ∪ F A B)) B γ) ∧
    Independent13.law q r (fun A B => ((F A B).card:ℝ)) ≤ cost

/-- Charge the level-two forest here, rather than again in a later level. -/
theorem general (G : Graph V) (E : Finset V → Edges V)
    (base : ∀ A, Local G (subgraph G (E A)) A 1 0 γ)
    (hq : 0 < q) (hq' : q ≤ 1) (hr : 0 < r) (hr' : r < q) :
    Result G E γ q r (4*(4*γ+1:ℝ)*((Fintype.card V:ℝ)*q^2/r) + Fintype.card V) := by
  obtain ⟨P,hP,cP⟩ := Independent13.paid G E base hq hq' hr hr'
  choose D cD hD using fun B : Finset V => forest G B
  let U (A B : Finset V) := (D B \ E A).filter fun e => G.adj e.1 e.2
  let F (A B : Finset V) := P A B ∪ U A B
  refine ⟨F,?_,?_⟩
  · intro A B
    obtain ⟨dis,adj,stage⟩ := hP A B
    refine ⟨disjoint_union_left.mpr ⟨dis,Disjoint.mono_left (filter_subset _ _) sdiff_disjoint⟩,
      fun e he => (mem_union.mp he).elim (adj e) (fun a => (mem_filter.mp a).2),?_⟩
    have hinc : E A ∪ P A B ⊆ E A ∪ F A B := union_subset_union (Subset.refl _) subset_union_left
    apply access (stage.more hinc)
    have keep (x y : V) (h : (subgraph G (D B)).adj x y) :
        (subgraph G (E A ∪ F A B)).adj x y := by
      have put (u v : V) (a : (u,v) ∈ D B) (g : G.adj u v) : (u,v) ∈ E A ∪ F A B := by
        by_cases k : (u,v) ∈ E A
        · exact mem_union_left _ k
        exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨a,k⟩,g⟩))
      exact ⟨h.1,h.2.imp (fun a => put _ _ a h.1) (fun a => put _ _ a (G.symm h.1))⟩
    intro x y m hy p
    obtain ⟨z,hz,t⟩ := hD B x y m hy p
    exact ⟨z,hz,t.lift keep⟩
  calc
    _ ≤ Independent13.law q r (fun A B => ((P A B).card:ℝ) + Fintype.card V) := by
      apply Promote.mono hq.le hq'
      intro A _
      apply Promote.mono hr.le (hr'.le.trans hq')
      intro B _
      have l : (U A B).card ≤ Fintype.card V :=
        (card_filter_le _ _).trans ((card_le_card sdiff_subset).trans (cD B))
      have k : (F A B).card ≤ (P A B).card + Fintype.card V :=
        (card_union_le _ _).trans (Nat.add_le_add_left l _)
      dsimp only
      exact_mod_cast k
    _ ≤ _ := by
      simp only [Independent13.law,Promote.add,Promote.const] at *
      exact add_le_add_left cP _

theorem square (G : Graph V) (E : Finset V → Edges V)
    (base : ∀ A, Local G (subgraph G (E A)) A 1 0 γ)
    (hq : 0 < q) (hq' : q ≤ 1) (hr : 0 < r) (hr' : r < q) (hs : r ≤ q^2) :
    Result G E γ q r ((16*γ+5:ℝ)*((Fintype.card V:ℝ)*q^2/r)) := by
  obtain ⟨F,hF,c⟩ := general G E base hq hq' hr hr'
  have h : (Fintype.card V:ℝ) ≤ (Fintype.card V:ℝ)*q^2/r :=
    (le_div_iff₀ hr).mpr (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _))
  exact ⟨F,hF,c.trans (by linarith only [h])⟩

theorem balanced (G : Graph V) (E : Finset V → Edges V)
    (base : ∀ A, Local G (subgraph G (E A)) A 1 0 γ)
    {a : ℝ} (ha : 1 < a) (hg : 1 ≤ γ) :
    Result G E γ (1/a^γ) (1/a^(2*γ+1)) ((16*γ+5:ℝ)*(Fintype.card V*a)) := by
  obtain ⟨hr,l,u,g,_⟩ := Independent13.rates ha hg
  obtain ⟨F,hF,c⟩ := general G E base (hr.trans l) u.le hr l
  rw [mul_div_assoc,g] at c
  refine ⟨F,hF,c.trans ?_⟩
  linarith only [le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) (Fintype.card V)) ha.le]
end Base513
end
