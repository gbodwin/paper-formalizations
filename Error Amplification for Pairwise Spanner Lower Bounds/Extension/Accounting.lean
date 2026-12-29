import Extension.Tokens
open Finset
namespace Extension.Tokens
variable {U : Type} [Fintype U] [DecidableEq U]

def sources (out : U → Finset U) (v : U) := univ.filter fun u => v ∈ out u

/-- Uniform predecessor and successor bounds yield both inequalities for
every layer. Transfers between layers relabel eligible tuples bijectively. -/
theorem all_rounds {k α : ℕ} (ha : 0 < α)
    (out : ℕ → U → Finset U) (next : ℕ → U ≃ U)
    (stock : ℕ → U → ℕ) (sent : ℕ → U → U → ℕ)
    (init : ∀ u, stock 0 u = 2^k*α)
    (deg : ∀ l < k, ∀ u, α ≤ (out l u).card ∧ (out l u).card ≤ 2*α)
    (indeg : ∀ l < k, ∀ v, α ≤ (sources (out l) v).card ∧ (sources (out l) v).card ≤ 2*α)
    (even : ∀ l < k, ∀ u, ∀ v ∈ out l u, ∀ w ∈ out l u, sent l u v ≤ sent l u w + 1)
    (mass : ∀ l < k, ∀ u, ∑ v ∈ out l u, sent l u v = stock l u)
    (shift : ∀ l < k, ∀ v, stock (l+1) (next l v) =
      ∑ u ∈ sources (out l) v, sent l u v) :
    (∀ l ≤ k, ∀ u, 2^(k-l)*α ≤ stock l u ∧ stock l u ≤ 2^(k+l)*α) ∧
    (∀ l < k, ∀ v, 2^(k-l-1)*α ≤ ∑ u ∈ sources (out l) v, sent l u v ∧
      ∑ u ∈ sources (out l) v, sent l u v ≤ 2^(k+l+1)*α) := by
  have bounds (l : ℕ) (hl : l ≤ k) (u : U) :
      2^(k-l)*α ≤ stock l u ∧ stock l u ≤ 2^(k+l)*α := by
    induction l generalizing u with
    | zero => simp [init]
    | succ l ih =>
      obtain ⟨v,rfl⟩ := (next l).surjective u
      rw [shift l hl,show k-(l+1) = k-l-1 by omega,← add_assoc k l 1,pow_succ' 2 (k+l)]
      apply balanced ha _ (out l) _ _ (indeg l hl v) (fun x _ => deg l hl x)
        (fun x h => (mem_filter.mp h).2) (fun x _ => even l hl x)
      intro x _
      rw [mass l hl,← pow_succ',show k-l-1+1 = k-l by omega]
      exact ih (by omega) x
  refine ⟨bounds,?_⟩
  intro l hl v
  rw [← shift l hl,show k-l-1 = k-(l+1) by omega,add_assoc k l 1]
  exact bounds _ hl _

/-- An assignment version of Lemma 2.4 with its missing constant restored.
C controls the full graph size per guaranteed block, including transition edges. -/
theorem intersection {P E B : Type} [Fintype P] [Fintype B] {k C : ℕ}
    (owner : Fin k → P × B ↪ E) (G H : Finset E) (pos : 0 < G.card)
    (size : G.card ≤ C*(Fintype.card P * Fintype.card B))
    (few : 2*C*k*H.card ≤ G.card) :
    ∃ p : P, ∀ i : Fin k, ∃ b : B, owner i (p,b) ∉ H := by
  classical
  by_contra! complete
  choose layer h using complete
  let f (z : P × B) := (layer z.1,owner (layer z.1) z)
  have inj : Function.Injective f := by
    intro x y he
    have e : layer x.1 = layer y.1 := congrArg Prod.fst he
    have a : owner (layer x.1) x = owner (layer y.1) y := congrArg Prod.snd he
    rw [e] at a
    exact (owner _).injective a
  have bound : (univ : Finset (P × B)).card ≤ ((univ : Finset (Fin k)) ×ˢ H).card :=
    card_le_card_of_injOn f (fun z _ => mem_product.mpr ⟨mem_univ _,h _ _⟩) inj.injOn
  rw [card_product,card_univ,card_univ,Fintype.card_prod,Fintype.card_fin] at bound
  have up := size.trans (Nat.mul_le_mul_left C bound)
  rw [mul_assoc (2*C),mul_assoc] at few
  omega
end Extension.Tokens
