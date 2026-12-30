import Hierarchy.Sampling
set_option autoImplicit false
namespace Hierarchy.Upper
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {G : Graph V} {E D : Edges V}
variable {A B : Set V} {x y z : V} {n γ i : ℕ}

variable {R K : ℕ}

def factor (R i : ℕ) := if i ≤ 1 then 1 else (R+4)^i

theorem assemble (G : Graph V) (A : ℕ → Set V) (empty : A (K+1) = ∅) (γ : ℕ)
    (E : Edges V) (base : Local G (subgraph G E) (A 1) 1 0 γ)
    (Z : ℕ) (charge : ∀ i, 2 ≤ i → i ≤ K →
      (pairs G (A i) (A (i+1))).card * (R+2*γ+2*γ)^i ≤ Z) :
    ∃ D : Edges V, D.card ≤ E.card + 2*((pairs G (A 1) (A 2)).card*(2*γ+1)) +
      (K+1)*Fintype.card V + (K+1)*Z ∧ Nonempty (Layers G (subgraph G D) K R γ (2*γ)) := by
  obtain ⟨D,hD,cD,jD⟩ := purchase base (A 2) ((R+2*γ+2*γ)^1)
  choose f cf hf using fun i => forest G (A i)
  let L (i : ℕ) := if 2 ≤ i then (R+2*γ+2*γ)^i else 0
  choose p cp hp using fun i => join_exact G (A i) (A (i+1)) (L i)
  let F := (Finset.range (K+1)).biUnion (fun i => f (i+1))
  let P := (Finset.range (K+1)).biUnion p
  let out := D ∪ F ∪ P
  have bF : F.card ≤ (K+1)*Fintype.card V := by
    rw [← Finset.card_range (K+1)]
    apply Finset.card_biUnion_le_card_mul
    exact fun _ _ => cf _
  have bP : P.card ≤ (K+1)*Z := by
    rw [← Finset.card_range (K+1)]
    apply Finset.card_biUnion_le_card_mul
    intro i hi
    apply le_trans (cp i)
    unfold L
    split
    · exact charge i (by assumption) (by have := Finset.mem_range.mp hi;omega)
    · simp
  have kd : D ⊆ out := Finset.subset_union_left.trans Finset.subset_union_left
  refine ⟨out,?_,⟨⟨A,fun _ _ e => e.1,baseMono base (hD.trans kd),?_,?_,empty⟩⟩⟩
  · exact (Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_union_le _ _).trans (Nat.add_le_add cD bF)) bP)
  · intro i hi hn
    apply (hf i).enlarge
    cases i with
    | zero => omega
    | succ i =>
      have inc : f (i+1) ⊆ F := Finset.subset_biUnion_of_mem (fun j => f (j+1))
        (Finset.mem_range.mpr (show i < K+1 by omega))
      exact inc.trans (Finset.subset_union_right.trans Finset.subset_union_left)
  · intro i hi hn
    by_cases he : i = 1
    · subst i; exact jD.enlarge kd
    have inc : p i ⊆ P := Finset.subset_biUnion_of_mem _ (Finset.mem_range.mpr (by omega))
    simpa [extra,margin,L,he,show 2 ≤ i by omega] using
      (hp i).enlarge (D := out) (inc.trans Finset.subset_union_right)

theorem build (G : Graph V) (A : ℕ → Set V) (start : A 0 = Set.univ) (empty : A (K+1) = ∅)
    (hk : 1 ≤ K) (Z : ℕ)
    (cost : ∀ i, i ≤ K → (pairs G (A i) (A (i+1))).card * factor R i ≤ Z) :
    ∃ D : Edges V, D.card ≤ (K+2)*Fintype.card V + (K+8)*Z ∧
      Nonempty (Layers G (subgraph G D) K R 1 2) := by
  obtain ⟨E,hE,base⟩ := first G (A 1)
  have hi : ∀ i, 2 ≤ i → i ≤ K → (pairs G (A i) (A (i+1))).card * (R+2*1+2*1)^i ≤ Z := by
    intro i hi hn
    have he : R+2*1+2*1 = R+4 := by omega
    simpa [factor,show ¬ i ≤ 1 by omega,he] using cost i hn
  obtain ⟨D,hD,T⟩ := assemble G A empty 1 E base Z hi
  have h0 := cost 0 (by omega)
  have h1 := cost 1 hk
  simp [factor,start] at h0 h1
  refine ⟨D,?_,T⟩
  linarith

end
end Hierarchy.Upper
