import Extension.Exact
open SimpleGraph Finset Amplification
open scoped Classical
namespace Extension
noncomputable section

/-- A worst-case bound indexed by two upper budgets. The bound itself is
evaluated at the budgets, not at the sizes of possibly smaller witnesses. -/
def Budget (a b L : ℝ) (d : ℕ) : Prop :=
  ∀ n s : ℕ, d ≤ s → s ≤ n →
    ∃ (V : Type) (_inst : Fintype V) (G : SimpleGraph V) (S : Finset V),
      Fintype.card V ≤ n ∧ S.card ≤ s ∧ ∀ H, Spans G H (S ×ˢ S) 0 →
        (n : ℝ)^a * (s : ℝ)^b ≤ L*H.edgeFinset.card

theorem family_iff_budget {a b L : ℝ} {d : ℕ} (hd : 2 ≤ d) (hl : 0 < L) :
    Family a b L d ↔ Budget a b L d := by
  constructor
  · intro h n s hds hsn
    obtain ⟨G,S,hS,lower⟩ := h n s hds hsn
    exact ⟨Fin n,inferInstance,G,S,(Fintype.card_fin _).le,hS.le,lower⟩
  intro h n s hds hsn
  obtain ⟨V,inst,G,S,hn,hs,hard⟩ := h n s hds hsn
  have space : feasible true n s := by simp [feasible,hd.trans hds,hsn]
  have size : count true (S ×ˢ S) ≤ s := by simpa [count,square]
  obtain ⟨F,Q,hQ,lower⟩ := pad G hl.le space hn size hard
  simp only [shape,ite_true] at hQ
  obtain ⟨T,ht,rfl⟩ := hQ
  exact ⟨F,T,ht,lower⟩

/-- A finite inverse transfer for p. 844. U is any common upper budget on
pairwise spanners over the specified rectangle. No asymptotic hypothesis. -/
theorem inverse {V : Type} [Fintype V] (G : SimpleGraph V) (S : Finset V)
    {k U : ℕ} (hk : 0 < k)
    (upper : ∀ (W : Type) [Fintype W] (F : SimpleGraph W) (P : Finset (W × W)),
      Fintype.card W ≤ overhead k*(Fintype.card V*S.card^(k-1)) →
      P.card ≤ 7*S.card^(k+1) →
      ∃ H, Spans F H P (2*k-1) ∧ H.edgeFinset.card ≤ U) :
    ∃ M, Spans G M (S ×ˢ S) 0 ∧ M.edgeFinset.card*S.card^(k-1) ≤ 2*32^k*U := by
  obtain ⟨M,hm,_,out⟩ := amplification G (S ×ˢ S) hk
  rw [square,card_product,← sq] at out
  obtain ⟨W,inst,F,P,h⟩ := out
  have eq : S.card^(k+1) = S.card^2*S.card^(k-1) := by rw [← pow_add]; congr 1; omega
  obtain ⟨H,hs,he⟩ := upper W F P h.vertices' (by rw [eq]; exact h.pairs')
  exact ⟨M,hm,(h.hard H hs).trans (Nat.mul_le_mul_left _ he)⟩

/-- The affine interpolation identity in Section 3, with the order
exponent 1+s(k-1). It holds for every real slope s ≥ 0. -/
theorem affine {k r : ℕ} {s : ℝ} (hs : 0 ≤ s) (hr : 0 < r) (a b : ℝ) :
    (a+s*b+s*((k-1 : ℕ) : ℝ))/(1+s*((k-1 : ℕ) : ℝ)) =
    a + (s*r/(1+s*((k-1 : ℕ) : ℝ))) * rate a b k r := by
  unfold rate
  have hn : (0 : ℝ) < 1+s*((k-1 : ℕ) : ℝ) := by positivity
  have h : (0 : ℝ) < r := by positivity
  field_simp
  ring
end
end Extension
