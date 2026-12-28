import RestorableShortestPaths.CoreWindowSampling

/-!
# Joint high-probability statements

A finite event holds with high probability at exponent c when the number
of bad tapes times n^c is at most the size of the tape space. Conditional
bounds may depend on all previous tapes, including the path family chosen
by the random edge weights. No independence between those events is used.
-/

namespace RestorableShortestPaths.Distributed.Truncated

open scoped Classical

variable {α β : Type} [Fintype α] [Fintype β] {n c c' : Nat}
    {P P' : α → Prop} {Q : α → β → Prop}

def Usually (n c : Nat) (P : α → Prop) : Prop :=
  (Finset.univ.filter (fun a => ¬ P a)).card*n^c ≤ Fintype.card α

theorem Usually.mono (h : Usually n c P) (hl : ∀ a, P a → P' a) : Usually n c P' := by
  apply Nat.le_trans _ h
  apply Nat.mul_le_mul_right
  apply Finset.card_le_card
  intro a ha
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun hp => (Finset.mem_filter.mp ha).2 (hl a hp)⟩

theorem Usually.weaken (h : Usually n c P) (hn : 0 < n) (hc : c' ≤ c) : Usually n c' P :=
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn hc)).trans h

theorem Usually.certain (h : ∀ a, P a) : Usually n c P := by
  simp [Usually,h]

theorem Usually.conditional (hn : 2 ≤ n) (hp : Usually n (c+1) P)
    (hq : ∀ a, P a → Usually n (c+1) (Q a)) :
    Usually n c (fun z : α × β => Q z.1 z.2) := by
  let fail := Finset.univ.filter (fun a => ¬ P a)
  let bad := fun a => Finset.univ.filter (fun b => ¬ Q a b)
  have he : (Finset.univ.filter (fun z : α × β => ¬ Q z.1 z.2)).card = ∑ a, (bad a).card := by
    rw [Finset.card_filter,Fintype.sum_prod_type]
    exact Finset.sum_congr rfl (fun a _ => (Finset.card_filter _ _).symm)
  have hh (a : α) : (bad a).card*n^(c+1) ≤
      (if ¬ P a then 1 else 0) * n^(c+1) * Fintype.card β + Fintype.card β := by
    by_cases ha : P a
    · simpa [ha] using (show (bad a).card*n^(c+1) ≤ Fintype.card β from hq a ha)
    · rw [ite_eq_left ha,Nat.one_mul,Nat.mul_comm]
      exact (Nat.mul_le_mul_left _ (bad a).card_le_univ).trans (Nat.le_add_right ..)
  unfold Usually
  rw [he,Fintype.card_prod]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < n by omega)
  calc
    _ = ∑ a, (bad a).card*n^(c+1) := by rw [← Finset.sum_mul,Nat.pow_succ,Nat.mul_assoc]
    _ ≤ ∑ a, ((if ¬ P a then 1 else 0) * n^(c+1) * Fintype.card β + Fintype.card β) :=
      Finset.sum_le_sum fun a _ => hh a
    _ = fail.card * n^(c+1) * Fintype.card β + Fintype.card α * Fintype.card β := by
      rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,← Finset.card_filter]
      simp [fail]
    _ ≤ Fintype.card α * Fintype.card β + Fintype.card α * Fintype.card β :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ hp) _
    _ = Fintype.card α * Fintype.card β * 2 := (Nat.mul_two _).symm
    _ ≤ _ := Nat.mul_le_mul_left _ hn

variable {r m : Nat} {G : Graph (Fin n)} {ρ : Family (Fin n)}
    {edge : Fin m → Arc (Fin n)}

theorem suitable_often (G : Graph (Fin n)) (ρ : Family (Fin n)) (f c : Nat)
    (hn : 2 ≤ n) (hr : 0 < r) :
    Usually n (c+1) (fun a : Sample.Mask n (denom r (Sample.blocks n c)) =>
      Suitable G ρ f r (Sample.blocks n c) a) := by
  unfold Usually
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  exact support_failure G ρ f c hn hr

open Local Randomized Isolation

def GoodWeights (G : Graph (Fin n)) (edge : Fin m → Arc (Fin n)) (a : Draws n m c) : Prop :=
  ATW G 3 (base n c) (numerator edge a)

theorem weights_often (h : Presentation G (List.ofFn edge)) (hn : 2 ≤ n) (c : Nat) :
    Usually n c (fun a : Draws n m (c+4) => GoodWeights G edge a) := by
  have hm := edge_cap h
  let enc := fun x : Sample n (c+4) => (x.val : Int)
  have hi : Function.Injective enc := fun x y he => Fin.ext (by simpa [enc] using he)
  have hl : 2*n^(2*3+4+c) ≤ 2^drawSize n (c+4) := by
    rw [show 2*3+4+c = 2*1+4+(c+4) by omega]
    exact sample_range _ _
  unfold Usually
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  apply Nat.le_trans _ (inverse_polynomial_failure (families G edge 3) enc hi hn hm hl)
  apply Nat.mul_le_mul_right
  apply Finset.card_le_card
  intro a ha
  simp only [Finset.mem_filter,Finset.mem_univ,true_and] at ha ⊢
  by_contra hbad
  exact ha (good_weight_at_scale (scale_large hm _) (BFS.Word.cover h) a hbad)

theorem GoodWeights.scheme {a : Draws n m c} (h : GoodWeights G edge a)
    (hm : 2*m ≤ n*(n-1)) :
    ∃ ρ, Generates G 3 (weight edge a) ρ ∧ Restorable G 3 ρ ∧
      FamilyFits G ρ (weight edge a) 3 (distanceSize n c) := by
  obtain ⟨ρ,hρ⟩ := ATW.generate h
  exact ⟨ρ,hρ,hρ.restorable h.1,fun F hv hf => fits a hm (hρ F hv hf)⟩

end RestorableShortestPaths.Distributed.Truncated
