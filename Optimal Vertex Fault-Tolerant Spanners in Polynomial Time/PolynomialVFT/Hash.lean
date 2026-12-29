import PolynomialVFT.Fast
noncomputable section
namespace PolynomialVFT
open SimpleGraph Finset VFTSpanners
open scoped ENNReal
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V]

variable {I R : Type} [Fintype I] [Fintype R]

theorem count_def {A : Type} [Fintype A] (P : A → Prop) [d : DecidablePred P] :
    count P = (univ.filter P).card := by
  unfold count
  congr 2

theorem count_prod {A B : Type} [Fintype A] [Fintype B] (P : A × B → Prop) :
    count P = ∑ a : A, count fun b => P (a,b) := by
  simp only [count,card_filter,Fintype.sum_prod_type]

theorem count_or {A : Type} [Fintype A] (P Q : A → Prop) :
    count (fun x => P x ∨ Q x) ≤ count P + count Q := by
  unfold count
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  simp [subset_iff]

theorem count_some {A B : Type} [Fintype A] (D : Finset B) (P : B → A → Prop) :
    count (fun a => ∃ b ∈ D, P b a) ≤ ∑ b ∈ D, count (P b) := by
  classical
  unfold count
  refine le_trans (card_le_card ?_) card_biUnion_le
  simp [subset_iff]

theorem count_not {A : Type} [Fintype A] (P : A → Prop) :
    count P + count (fun a => ¬ P a) = Fintype.card A := by
  unfold count
  rw [← card_univ]
  simp only [card_filter]
  rw [← sum_add_distrib]
  convert (card_eq_sum_ones (univ : Finset A)).symm using 1
  apply sum_congr rfl
  intro x _
  by_cases hx : P x <;> simp [hx]

/-- Collision part of Definition 3 at the parameters used in §5. -/
def Sparse (h : I → V → R) (f : ℕ) : Prop :=
  ∀ u v, u ≠ v → 4*f * count (fun i => h i u = h i v) ≤ Fintype.card I

variable [Fintype V]

/-- Each unordered pair occurs in both directions. Empty diagonal entries
are inert. The optional size truncation is used to handle unbalanced hashes. -/
def pair (h : I → V → R) (j : I × R × R) : Finset V :=
  univ.filter (fun x => h j.1 x = j.2.1 ∨ h j.1 x = j.2.2)

def sets (h : I → V → R) (f : ℕ) (j : I × R × R) : Finset V :=
  if j.2.1 ≠ j.2.2 ∧ f * (pair h j).card ≤ 20 * Fintype.card V then pair h j else ∅

omit [Fintype I] in
theorem pair_count (h : I → V → R) (i : I) (u v : V) (f : ℕ) :
    count (fun p : R × R => s(u,v).toFinset ⊆ sets h f (i,p)) ≤
      2 + (if h i u = h i v then 2*Fintype.card R else 0) := by
  classical
  let P := fun p : R × R => s(u,v).toFinset ⊆ sets h f (i,p)
  have hm : ∀ p, P p → (h i u = p.1 ∨ h i u = p.2) ∧ (h i v = p.1 ∨ h i v = p.2) := by
    rintro ⟨a,b⟩ hp
    unfold P sets at hp
    split at hp
    · simpa [Sym2.toFinset_mk_eq,pair,insert_subset_iff,singleton_subset_iff] using hp
    · simp [Sym2.toFinset_mk_eq] at hp
  change count P ≤ _
  rw [count_def P]
  split
  · have hsub : univ.filter P ⊆ ({h i u} ×ˢ univ) ∪ (univ ×ˢ {h i u}) := by
      rintro ⟨a,b⟩ hp
      simpa [eq_comm] using (hm (a,b) (mem_filter.mp hp).2).1
    refine le_trans (card_le_card hsub) ?_
    apply le_trans (card_union_le _ _)
    simp
    omega
  · rename_i hne
    have hsub : univ.filter P ⊆ {(h i u,h i v),(h i v,h i u)} := by
      rintro ⟨a,b⟩ hp
      have hh := hm _ (mem_filter.mp hp).2
      simp only [mem_insert, mem_singleton, Prod.mk.injEq]
      dsimp at hh
      grind
    refine le_trans (card_le_card hsub) ?_
    simpa using (card_le_two (a := (h i u,h i v)) (b := (h i v,h i u)))

theorem hits_upper {h : I → V → R} {f D : ℕ} (hc : Sparse h f)
    (hr : Fintype.card R ≤ 4*D*f) (u v : V) (huv : u ≠ v) :
    hits (sets h f) s(u,v) ≤ (2+2*D) * Fintype.card I := by
  unfold hits
  rw [count_prod]
  apply le_trans (sum_le_sum fun i _ => pair_count h i u v f)
  rw [sum_add_distrib,sum_const,← sum_filter,sum_const,card_univ,smul_eq_mul,smul_eq_mul]
  have ha := Nat.mul_le_mul_left (2*D) (hc u v huv)
  unfold count at ha
  have hb := Nat.mul_le_mul_left (count fun i => h i u = h i v) hr
  unfold count at hb
  nlinarith only [ha,hb]

omit [DecidableEq V] [Fintype R] in
theorem mass_bound {h : I → V → R} {f : ℕ} (hf : f ≤ Fintype.card V) (hc : Sparse h f)
    (u v : V) :
    f * ∑ i : I, (pair h (i,h i u,h i v)).card ≤
      3 * Fintype.card V * Fintype.card I := by
  have one (x : V) : f * count (fun i => h i x = h i u ∨ h i x = h i v) ≤
      Fintype.card I + (if x = u then f*Fintype.card I else 0) +
        (if x = v then f*Fintype.card I else 0) := by
    have aux (y : V) : 4*f * count (fun i => h i x = h i y) ≤ Fintype.card I +
        4*(if x = y then f*Fintype.card I else 0) := by
      split
      · subst y
        simp [count]
        nlinarith
      · exact le_trans (hc _ _ ‹x ≠ y›) (Nat.le_add_right _ _)
    have h0 := Nat.mul_le_mul_left f (count_or (fun i => h i x = h i u)
      (fun i => h i x = h i v))
    nlinarith only [h0,aux u,aux v,Nat.zero_le (Fintype.card I)]
  have hh := sum_le_sum (s := univ) (fun x _ => one x)
  rw [← mul_sum] at hh
  simp only [sum_add_distrib,sum_const,card_univ,smul_eq_mul,sum_ite_eq',mem_univ,
    ↓reduceIte] at hh
  simp only [count_def] at hh
  simp only [pair,card_filter] at hh ⊢
  rw [sum_comm]
  refine le_trans hh ?_
  nlinarith [Nat.mul_le_mul_right (Fintype.card I) hf]

end PolynomialVFT
