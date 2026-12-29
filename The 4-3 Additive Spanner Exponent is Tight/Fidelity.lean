import Additive

/-! A direct consumer written against the labelled public interface.
The graph sequence is chosen before the sparsity multiplier. A compressor
may choose a different code and decoder at every size. -/
namespace Fidelity

theorem fixedSequence (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n : ℕ → ℕ, ∃ G : ∀ i, SimpleGraph (Fin (n i)),
      (∀ i, i ≤ n i) ∧
      ∀ C : ℝ, ∃ i₀ : ℕ, ∀ i ≥ i₀, ∀ H : SimpleGraph (Fin (n i)),
        H ≤ G i → (Nat.card H.edgeSet : ℝ) ≤ C*(n i : ℝ)^(4/3-ε) →
        ∃ x y, ∃ d g : ℕ, (G i).edist x y = ↑d ∧ ↑(d+g) ≤ H.edist x y ∧
          (n i : ℝ)^δ < (g : ℝ) := by
  obtain ⟨δ,hδ,all⟩ := AdditiveLB.theorem_one ε hε
  choose n lo gs using fun i : ℕ ↦ all i (Nat.cast_nonneg _) i
  choose G good using gs
  refine ⟨δ,hδ,n,G,lo,fun C ↦ ?_⟩
  obtain ⟨j,hj⟩ := exists_nat_gt C
  refine ⟨j,fun i hi H sub small ↦ good i H sub (small.trans ?_)⟩
  apply mul_le_mul_of_nonneg_right (hj.le.trans (by exact_mod_cast hi))
  positivity

def Scheme (size error : ℝ) : Prop :=
  ∃ (C D : ℝ) (N : ℕ), 0 ≤ C ∧ 0 ≤ D ∧ ∀ n ≥ N,
  ∃ (encode : SimpleGraph (Fin n) → List Bool)
    (answer : List Bool → Fin n → Fin n → Option ℝ),
  (∀ G, ((encode G).length : ℝ) ≤ C*(n : ℝ)^size) ∧
  ∀ (G : SimpleGraph (Fin n)) (x y : Fin n),
    (G.edist x y = ⊤ → answer (encode G) x y = none) ∧
    ∀ m : ℕ, G.edist x y = ↑m →
      ∃ z : ℝ, answer (encode G) x y = some z ∧ (m : ℝ) - D*(n : ℝ)^error ≤ z ∧
        z ≤ (m : ℝ) + D*(n : ℝ)^error

private theorem rules_out (s e : ℝ) (h : AdditiveLB.NoCode s e) : ¬ Scheme s e := by
  rintro ⟨C,D,N,hC,hD,scheme⟩
  obtain ⟨n,hn,test⟩ := h C D hC hD N
  obtain ⟨encode,answer,hs,good⟩ := scheme n hn
  obtain ⟨G,x,y,bad⟩ := test encode answer hs
  obtain ⟨inf,fin⟩ := good G x y
  apply bad
  by_cases top : G.edist x y = ⊤
  · exact Or.inl ⟨top,inf top⟩
  obtain ⟨p,hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top top
  obtain ⟨z,eq,lo,up⟩ := fin p.length hp.symm
  exact Or.inr ⟨p.length,z,hp.symm,eq,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem compressionExponents (ε : ℝ) (hε : 0 < ε) :
    (∃ δ : ℝ, 0 < δ ∧ ¬ Scheme (4/3-ε) δ) ∧
    (∃ δ : ℝ, 0 < δ ∧ ¬ Scheme (1+δ) (1/22-ε)) := by
  obtain ⟨δ,hδ,a⟩ := AdditiveLB.theorem_two ε hε
  obtain ⟨η,hη,b⟩ := AdditiveLB.theorem_three ε hε
  exact ⟨⟨δ,hδ,rules_out _ _ a⟩,⟨η,hη,rules_out _ _ b⟩⟩

#print axioms fixedSequence
#print axioms compressionExponents
end Fidelity
