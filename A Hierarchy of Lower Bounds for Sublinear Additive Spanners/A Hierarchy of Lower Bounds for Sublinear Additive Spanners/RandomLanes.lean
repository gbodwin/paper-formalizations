import Ledger
import Coins
set_option autoImplicit false
open Hierarchy Hierarchy.Upper Hierarchy.Upper.Promote Finset
open scoped Classical
noncomputable section
namespace Lanes
variable {T W : ℕ} {q p : ℝ}

def emptyLabel (u : Label T) (C _B : Finset (V T W)) := ∀ w, leaf u w ∉ C
theorem empty_prob (q p : ℝ) (u : Label T) (W : ℕ) :
    prob q p (emptyLabel (W := W) u) = (1-q)^W := by
  let Z := (univ : Finset (Fin W)).image (leaf u)
  have h : Z.card = W := by
    have inj : Function.Injective (leaf u : Fin W → V T W) := by
      intro x y e
      simpa [leaf] using e
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  have e : ∀ C : Finset (V T W), (∀ w, leaf u w ∉ C) = (∀ x ∈ Z, x ∉ C) := by
    intro C
    simp [Z]
  simp only [prob,ex,emptyLabel,e,const]
  rw [miss _ Z _ (subset_univ _),h]

theorem chance (r : Rates q p) (s : S T)
    (a : (Fintype.card (Core T) : ℝ)*q ≤ 1/8)
    (b : (Fintype.card (Label T) : ℝ)*(1-q)^W ≤ 1/8)
    (c : ((localSet s W).card : ℝ)*(p*q) ≤ 1/4) :
    (1:ℝ)/2 ≤ prob (X := V T W) q p (fun C B => Good C B s) := by
  let U (C _B : Finset (V T W)) := ∃ x ∈ (univ : Finset (Core T)), Sum.inl x ∈ C
  let F (C B : Finset (V T W)) := ∃ u ∈ univ, emptyLabel u C B
  let R (_C B : Finset (V T W)) := ∃ x ∈ localSet s W, x ∈ B
  have hu : prob q p U ≤ 1/8 :=
    (union_bound r univ (fun x C _ => (Sum.inl x : V T W) ∈ C)
      (fun _ => (firstHit _ _ _).le)).trans (by rw [card_univ];exact a)
  have hf : prob q p F ≤ 1/8 :=
    (union_bound r univ (emptyLabel (T := T) (W := W))
      (fun _ => (empty_prob _ _ _ _).le)).trans (by rw [card_univ];exact b)
  have hr : prob q p R ≤ 1/4 :=
    (union_bound r (localSet s W) (fun x _ B => x ∈ B)
      (fun _ => (secondHit _ _ _).le)).trans c
  have combine : 1 ≤ prob q p U + prob q p F + (prob q p R +
      prob (X := V T W) q p (fun C B => Good C B s)) := by
    unfold prob
    rw [← ex_add,← ex_add,← ex_add]
    have e : ex q p (fun _ _ : Finset (V T W) => 1) = 1 := by simp [ex,const]
    refine e.symm.le.trans (ex_mono r ?_)
    intro C B _
    have n1 := nn (U C B)
    have n2 := nn (F C B)
    have n3 := nn (R C B)
    have n4 := nn (Good C B s)
    by_cases x : U C B
    · linarith [yes x]
    by_cases y : F C B
    · linarith [yes y]
    by_cases z : R C B
    · linarith [yes z]
    have g : Good C B s := by
      refine ⟨⟨fun t h => x ⟨t,mem_univ _,h⟩,?_⟩,fun t ht h => z ⟨t,ht,h⟩⟩
      intro t
      by_contra! h
      exact y ⟨t,mem_univ _,h⟩
    linarith [yes g]
  linarith

abbrev Rule (X : Type) := Finset X → Finset X → Edges X
def Works {X : Type} (margin : ℕ) (F : Graph X) (E : Rule X) :=
  ∀ C B, B ⊆ C → Serves margin F C B (E C B)
def expense {X : Type} [Fintype X] (q p : ℝ) (E : Rule X) :=
  ex q p (fun C B => ((E C B).card : ℝ))

theorem bill {margin : ℕ} (hm : margin ≤ 1) (r : Rates q p)
    (a : (Fintype.card (Core T) : ℝ)*q ≤ 1/8)
    (b : (Fintype.card (Label T) : ℝ)*(1-q)^W ≤ 1/8)
    (c : ∀ s : S T, ((localSet s W).card : ℝ)*(p*q) ≤ 1/4)
    (E : Rule (V T W)) (ok : Works margin (G T W) E) :
    (D T : ℝ)*D T*(1/2)*(P T * (P T : ℝ)) ≤ expense q p E := by
  let f (s : S T) (C B : Finset (V T W)) := bit (Good C B s)
  have lower : (D T : ℝ)*D T*(1/2) ≤ ex q p (fun C B => ∑ s, f s C B) := by
    rw [ex_sum q p univ f]
    apply le_trans _ (sum_le_sum (s := univ) (fun s _ => chance r s a b (c s)))
    simp [S,I]
  apply le_trans (mul_le_mul_of_nonneg_right lower (by positivity))
  have mul (k : ℝ) (g : Finset (V T W) → Finset (V T W) → ℝ) :
      ex q p g*k = ex q p (fun C B => g C B*k) := by
    simp only [ex,avg,sum_mul,mul_assoc]
  rw [mul]
  apply ex_mono r
  intro C B h
  have l := (Nat.cast_le (α := ℝ)).mpr (count hm h (ok C B h))
  rw [Nat.cast_mul,Nat.cast_mul] at l
  have e : (∑ s, f s C B) = ((univ.filter (Good C B)).card:ℝ) := by
    unfold f bit
    rw [← sum_filter]
    simp
  rw [e]
  exact l
end Lanes
end
