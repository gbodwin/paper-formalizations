import Directed.Uniform

namespace Directed
open Finset
variable {V K : Type} {G : V → V → Prop} {S L : Finset V} {a b : V}

theorem Can.ends (h : Can G S a b) (hne : a ≠ b) :
    G a b ∨ ∃ u ∈ S, ∃ v ∈ S, G a u ∧ Can G S u v ∧ G v b := by
  induction h with
  | refl => contradiction
  | edge e => exact .inl e
  | @step a x b e hx _ ih =>
    by_cases eq : x = b
    · subst x
      exact .inl e
    rcases ih eq with he | ⟨u,hu,v,hv,e',hc,ev⟩
    · exact .inr ⟨x,hx,x,hx,e,.refl _,he⟩
    · exact .inr ⟨x,hx,v,hv,e,.step e' hu hc,ev⟩

def residual (G : V → V → Prop) (L : Finset V) (x y : V) := G x y ∧ y ∉ L

theorem remain (h : Can G S a b) (hb : b ∉ L) (hs : ∀ x ∈ S, x ∉ L) :
    Can (residual G L) S a b := by
  induction h with
  | refl => exact .refl _
  | edge e => exact .edge ⟨e,hb⟩
  | step e hx _ ih => exact .step ⟨e, hs _ hx⟩ hx (ih hb)

theorem forget [DecidableEq V] (h : Can (residual G L) S a b) : Can G (S \ L) a b := by
  induction h with
  | refl => exact .refl _
  | edge e => exact .edge e.1
  | step e hx _ ih => exact .step e.1 (mem_sdiff.mpr ⟨hx,e.2⟩) ih

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {w c : V → K} {X : Finset V} {A W r : K}

theorem union_bound [DecidableEq V] (hw : ∀ x, 0 ≤ w x) (S T : Finset V) :
    ∑ x ∈ S ∪ T, w x ≤ ∑ x ∈ S, w x + ∑ x ∈ T, w x := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun x _ => hw x)

theorem light_pair [DecidableEq V] (hw : ∀ x, 0 ≤ w x) (hf : Far G w a b)
    {u v : V} (e : G a u) (e' : G v b) (hu : w u ≤ 1/4) (hv : w v ≤ 1/4) :
    Far (residual G L) (boosted w L) u v := by
  intro T ht
  let U := T \ L
  have h1 : 1 ≤ ∑ x ∈ ({u} ∪ {v} : Finset V) ∪ U, w x := by
    apply hf
    exact .step e (by simp) (((forget ht).mono subset_union_right).join (by simp) (.edge e'))
  have h2 := h1.trans (union_bound hw _ _)
  have h3 := union_bound hw {u} {v}
  simp only [sum_singleton] at h3
  have h4 : ∑ x ∈ T, boosted w L x = 2 * ∑ x ∈ U, w x := by
    unfold U
    rw [mul_sum, sdiff_eq_filter, sum_filter]
    exact sum_congr rfl fun x _ => by simp [boosted]
  rw [h4]
  linarith

theorem heavy_correct [DecidableEq V] (hw : ∀ x, 0 ≤ w x)
    (hl : ∀ x, x ∉ L → w x ≤ 1/4)
    (hx : Cuts (residual G L) (boosted w L) X) : Cuts G w (L ∪ X) := by
  intro a b hf S hs
  by_cases e : ∃ x ∈ S, x ∈ L
  · obtain ⟨x,hm,he⟩ := e
    exact ⟨x,hm,mem_union_left _ he⟩
  push Not at e
  have hne : a ≠ b := by
    rintro rfl
    exact one_pos.not_ge (by simpa only [sum_empty] using hf ∅ (.refl a) : (1 : K) ≤ 0)
  rcases hs.ends hne with he | ⟨u,hu,v,hv,ha,hc,hb⟩
  · exact (one_pos.not_ge (by simpa only [sum_empty] using hf ∅ (.edge he) : (1 : K) ≤ 0)).elim
  obtain ⟨x,hm,he⟩ := hx u v
    (light_pair hw hf ha hb (hl u (e u hu)) (hl v (e v hv))) S (remain hc (e v hv) e)
  exact ⟨x,hm,mem_union_right _ he⟩

def VertexBound (n : ℕ) (W A : K) : Prop :=
  ∀ (U : Type) [Fintype U] (H : U → U → Prop) (c w : U → K),
    Fintype.card U ≤ n → (∀ x, 0 ≤ c x) → (∀ x, 0 ≤ w x) → (∑ x, w x) ≤ W →
    ∃ X : Finset U, Cuts H w X ∧ ∑ x ∈ X, c x ≤ bill c w * A

/-- Finite version of v3 Theorem 32 with separate accounting for the two parts. -/
theorem self_reduce [Fintype V] (G : V → V → Prop) (hc : ∀ x, 0 ≤ c x)
    (hw : ∀ x, 0 ≤ w x) (hr : 1 ≤ r)
    (solve : VertexBound (Fintype.card V) ((Fintype.card V : K) / (2*r)) A) :
    ∃ X : Finset V, Cuts G w X ∧ ∑ x ∈ X, c x ≤ bill c w * max (4*r) (2*A) := by
  classical
  have hr0 := zero_lt_one.trans_le hr
  let L := univ.filter (fun x => 1 / (4*r) ≤ w x)
  have hl : ∀ x, x ∉ L → w x < 1/(4*r) :=
    fun x hx => lt_of_not_ge fun e => hx (mem_filter.mpr ⟨mem_univ _,e⟩)
  have hu : ∀ x, 0 ≤ boosted w L x := by
    intro x
    unfold boosted
    split
    · exact le_rfl
    · exact mul_nonneg (by norm_num) (hw x)
  have hsum : ∑ x, boosted w L x ≤ (Fintype.card V : K) / (2*r) := by
    calc
      _ ≤ ∑ _ : V, 2 * (1/(4*r)) := by
        apply sum_le_sum
        intro x _
        unfold boosted
        split
        · positivity
        next e => exact mul_le_mul_of_nonneg_left (hl x e).le (by norm_num)
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; field_simp; ring
  obtain ⟨X,hx,hcost⟩ := solve V (residual G L) c (boosted w L) le_rfl hc hu hsum
  have hq : 1/(4*r) ≤ (1:K)/4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  refine ⟨L ∪ X, heavy_correct hw (fun x e => (hl x e).le.trans hq) hx, ?_⟩
  let M := max (4*r) (2*A)
  have eq : ∑ x ∈ L, c x = ∑ x, if x ∈ L then c x else 0 := by rw [sum_ite_mem,univ_inter]
  refine (union_bound hc L X).trans ((add_le_add le_rfl hcost).trans ?_)
  rw [eq,bill,bill,sum_mul,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have h0 := mul_nonneg (hc x) (hw x)
  by_cases e : x ∈ L
  · have h1 := (div_le_iff₀ (show 0 < 4*r by positivity)).mp (mem_filter.mp e).2
    simp only [boosted,e,↓reduceIte,mul_zero,zero_mul,add_zero]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) h0)
    rw [mul_assoc]
    exact le_mul_of_one_le_right (hc x) h1
  · simp only [boosted,e,↓reduceIte,zero_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) h0)
    exact le_of_eq (by ring)

end Directed
