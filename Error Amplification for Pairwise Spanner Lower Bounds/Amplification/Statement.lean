import Amplification.Prepare
open SimpleGraph Finset
namespace Amplification
open scoped Classical
noncomputable section

/-- Finite conclusion with all multiplicative constants uniform in the input.
m is the minimum preserver size. Consequently the output edge lower bound
also follows by taking H equal to the output graph itself. -/
structure Conclusion (n p t m k : ℕ) {W : Type} [Fintype W]
    (G : SimpleGraph W) (P : Finset (W × W)) : Prop where
  vertices : n*t^(k-1) ≤ Fintype.card W
  vertices' : Fintype.card W ≤ (10*(k+k*k)*10^k) * (n*t^(k-1))
  pairs : p*t^(k-1) ≤ P.card
  pairs' : P.card ≤ 7*(p*t^(k-1))
  endpoints : t^k ≤ (terminals P).card
  endpoints' : (terminals P).card ≤ 2*10^k * t^k
  edges : G.edgeFinset.card ≤ (36*(k+k*k)*10^k) * (m*t^(k-1))
  hard : ∀ H, Spans G H P (2*k-1) → m*t^(k-1) ≤ (2*32^k)*H.edgeFinset.card

def Output (n p t m k : ℕ) : Prop :=
  ∃ (W : Type) (_inst : Fintype W) (G : SimpleGraph W) (P : Finset (W × W)),
    Conclusion n p t m k G P

variable {n p t m k : ℕ}

lemma power (hk : 0 < k) (x : ℕ) : x^k = x*x^(k-1) := by
  rw [← pow_succ',Nat.sub_add_cancel hk]

lemma finish {W : Type} [Fintype W] (G : SimpleGraph W) (P : Finset (W × W))
    (A : Finset W) (hk : 0 < k) (ht : t ≤ 2*p) (hp : p ≤ t^2)
    (hn : n*t^(k-1) ≤ Fintype.card W)
    (hn' : Fintype.card W ≤ (10*(k+k*k)*10^k) * (n*t^(k-1)))
    (hP : P.card ≤ 4*(p*t^(k-1)))
    (hA : t^k ≤ A.card) (hA' : A.card ≤ 2*10^k*t^k)
    (hsub : P ⊆ A ×ˢ A)
    (he : G.edgeFinset.card ≤ (36*(k+k*k)*10^k) * (m*t^(k-1)))
    (hard : ∀ H, Spans G H P (2*k-1) → m*t^(k-1) ≤ (2*32^k)*H.edgeFinset.card) :
    Output n p t m k := by
  obtain ⟨U,hU,hu⟩ := exists_subset_card_eq hA
  have space : p*t^(k-1) ≤ (U ×ˢ U).card := by
    rw [card_product,hu]
    by_cases hz : t = 0
    · subst t; simp at hp; simp [hp]
    calc
      _ ≤ t^2*t^(k-1) := Nat.mul_le_mul_right _ hp
      _ = t^(2+(k-1)) := (pow_add ..).symm
      _ ≤ t^(k+k) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = _ := pow_add ..
  obtain ⟨Q,hQ,hq⟩ := exists_subset_card_eq space
  let diag := U.image (fun u => (u,u))
  let R := P ∪ Q ∪ diag
  have sub : R ⊆ A ×ˢ A := by
    intro r hr
    rcases mem_union.mp hr with hu|hd
    · rcases mem_union.mp hu with h|h
      · exact hsub h
      exact (product_subset_product hU hU) (hQ h)
    obtain ⟨u,h,rfl⟩ := mem_image.mp hd
    exact mem_product.mpr ⟨hU h,hU h⟩
  refine ⟨W,inferInstance,G,R,hn,hn',?_,?_,?_,?_,he,?_⟩
  · rw [← hq]
    exact card_le_card (fun _ h => mem_union_left _ (mem_union_right _ h))
  · have hd := (card_image_le (s := U) (f := fun u => (u,u))).trans_eq hu
    rw [power hk t] at hd
    have h := hd.trans (Nat.mul_le_mul_right _ ht)
    have h' := card_union_le (P ∪ Q) diag
    have h'' := card_union_le P Q
    rw [mul_assoc] at h
    unfold R diag at *
    omega
  · rw [← hu]
    apply card_le_card
    intro u h
    have hd : (u,u) ∈ R := mem_union_right _ (mem_image_of_mem _ h)
    exact mem_union_left _ (mem_image_of_mem _ hd)
  · apply le_trans _ hA'
    apply card_le_card
    intro u h
    rcases mem_union.mp h with h|h
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      exact (mem_product.mp (sub hq)).1
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      exact (mem_product.mp (sub hq)).2
  · exact fun H hs => hard H ⟨hs.1,fun q h => hs.2 q (mem_union_left _ (mem_union_left _ h))⟩

lemma growth (hk : 0 < k) {x y t a b : ℕ} (hx : x ≤ a*b) (hy : t ≤ a*b) (hs : y ≤ 10*t)
    :
    k*(y^(k-1)*x) + k*k*y^k ≤ (a*(k+k*k)*10^k)*(b*t^(k-1)) := by
  have h₁ : y^(k-1) ≤ 10^k*t^(k-1) := by
    apply (Nat.pow_le_pow_left hs _).trans
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  have h₂ : y^k ≤ 10^k*(a*b*t^(k-1)) := by
    apply (Nat.pow_le_pow_left hs _).trans
    rw [mul_pow,power hk t]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      hy)
  apply (Nat.add_le_add (Nat.mul_le_mul_left k (Nat.mul_le_mul h₁ hx))
    (Nat.mul_le_mul_left (k*k) h₂)).trans
  exact le_of_eq (by ring)
end
end Amplification
