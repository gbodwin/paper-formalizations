import Bounds13
set_option autoImplicit false
open Hierarchy Hierarchy.Upper
open scoped Classical
noncomputable section
namespace Walk13
variable {V : Type} {G S : Graph V} {x y : V} {γ ℓ K R d : ℕ}

variable [Fintype V]
theorem assemble (G : Graph V) (A : ℕ → Set V) (empty : A (K+1) = ∅) (γ : ℕ)
    (E : Edges V) (base : Local G (subgraph G E) (A 1) 1 0 γ)
    (Z : ℕ) (charge : ∀ i, 2 ≤ i → i ≤ K →
      (pairs G (A i) (A (i+1))).card * (R+2*γ)^i ≤ Z) :
    ∃ D : Edges V, D.card ≤ E.card + 2*((pairs G (A 1) (A 2)).card*(4*γ+1)) +
      (K+1)*Fintype.card V + (K+1)*Z ∧ Nonempty (System G (subgraph G D) K R γ) := by
  obtain ⟨D,_,cD,jD⟩ := Walk13.purchase base (A 2)
  choose f cf hf using fun i => forest G (A i)
  let L (i : ℕ) := if 2 ≤ i then (R+2*γ)^i else 0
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
  refine ⟨out,?_,⟨⟨A,fun _ _ e => e.1,jD.more kd,?_,?_,empty⟩⟩⟩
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
    have inc : p i ⊆ P := Finset.subset_biUnion_of_mem _ (Finset.mem_range.mpr (by omega))
    simpa [L,hi] using
      (hp i).enlarge (D := out) (inc.trans Finset.subset_union_right)

open Fintype
def highSize (n γ K w : ℕ) :=
  (2*(K:ℝ)+10*γ+11)*(n:ℝ)^((1:ℝ)+1/den γ K)*(w:ℝ)^highH γ K

theorem highBuild (h : Girth G γ) (hg : 0 < γ) (hn : 0 < card V) (hk : 1 ≤ K) (R : ℕ) :
    ∃ D : Edges V, (D.card:ℝ) ≤ highSize (card V) γ K (R+2*γ) ∧
      Nonempty (System G (subgraph G D) K R γ) := by
  let w := R+2*γ
  have hw : 0 < w := by unfold w;omega
  let a := growthRate (card V) γ K w
  obtain ⟨A,E,top,b,c,steps⟩ := sequence h hg hn hk hw
  have hi (i : ℕ) (hi : 2 ≤ i) (hj : i ≤ K) :
      (pairs G (A i) (A (i+1))).card * (R+2*γ)^i ≤ ⌊card V*a⌋₊ := by
    rw [show R+2*γ = w by unfold w; omega]
    simpa [weight,show i ≠ 1 by omega] using steps i (by omega) hj
  obtain ⟨D,e,T⟩ := Walk13.assemble G A top γ E b _ hi
  refine ⟨D,?_,T⟩
  have g := steps 1 le_rfl hk
  simp only [weight,↓reduceIte,mul_one] at g
  have ha : 1 ≤ a := rate_ge hn γ K hw
  have hl : (card V:ℝ) ≤ card V*a := le_mul_of_one_le_right (by positivity) ha
  have hf := Nat.floor_le (show (0:ℝ) ≤ card V*a by positivity)
  have hb := (Nat.cast_le (α := ℝ)).mpr g
  have hd := (Nat.cast_le (α := ℝ)).mpr e
  push_cast at hd
  unfold highSize
  rw [mul_assoc,← rate_size]
  change (D.card:ℝ) ≤ _ * (card V*a)
  change (E.card:ℝ) ≤ _ * (card V*a) at c
  linarith only [hd,c,mul_le_mul_of_nonneg_left (hb.trans hf)
    (by positivity : (0:ℝ) ≤ 2*(4*(γ:ℝ)+1)),
    mul_le_mul_of_nonneg_left hl (by positivity : (0:ℝ) ≤ K+1),
    mul_le_mul_of_nonneg_left hf (by positivity : (0:ℝ) ≤ K+1)]
end Walk13
end
