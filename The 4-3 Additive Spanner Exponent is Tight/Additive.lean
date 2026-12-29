import Additive.Deletion
import Additive.Label
import Additive.Density
import Additive.Average

/-! Public statements in numbered-vertex and arbitrary bit-list form.
No graph construction definitions occur in the conclusions. -/
namespace AdditiveLB
open SimpleGraph

theorem theorem_one (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ C : ℝ, 0 ≤ C → ∀ n₀ : ℕ, ∃ n ≥ n₀,
    ∃ G : SimpleGraph (Fin n), ∀ H : SimpleGraph (Fin n), H ≤ G →
      (Nat.card H.edgeSet : ℝ) ≤ C * (n : ℝ)^(4/3-ε) →
      ∃ x y, ∃ d g : ℕ, G.edist x y = ↑d ∧ ↑(d+g) ≤ H.edist x y ∧
        (n : ℝ)^δ < (g : ℝ) := by
  obtain ⟨δ,hδ,f⟩ := four_thirds ε hε
  refine ⟨δ,hδ,fun C hC n₀ ↦ ?_⟩
  obtain ⟨n,hn,sp,_⟩ := labelled f C 1 hC zero_le_one n₀
  rw [one_mul] at sp
  exact ⟨n,hn,sp⟩

/-- No encoder of arbitrary finite binary lists and decoder of real estimates
(with an optional infinity value) can meet these two bounds simultaneously. -/
def NoCode (s e : ℝ) : Prop :=
  ∀ C D : ℝ, 0 ≤ C → 0 ≤ D → ∀ n₀ : ℕ, ∃ n ≥ n₀,
  ∀ (encode : SimpleGraph (Fin n) → List Bool)
    (decode : List Bool → Fin n → Fin n → Option ℝ),
    (∀ G, ((encode G).length : ℝ) ≤ C*(n : ℝ)^s) →
    ∃ G x y, ¬ ((G.edist x y = ⊤ ∧ decode (encode G) x y = none) ∨
      ∃ d : ℕ, ∃ z : ℝ, G.edist x y = ↑d ∧ decode (encode G) x y = some z ∧
        |z - (d : ℝ)| ≤ D*(n : ℝ)^e)

theorem lists {s e : ℝ} (h : Family s e) : NoCode s e := by
  intro C D hC hD n₀
  obtain ⟨n,hn,_,bound⟩ := labelled h C D hC hD n₀
  refine ⟨n,hn,fun encode decode hs ↦ ?_⟩
  let b := ⌊C*(n : ℝ)^s⌋₊
  have hb : (b : ℝ) ≤ C*(n : ℝ)^s := Nat.floor_le (by positivity)
  let f : SimpleGraph (Fin n) → Bits b := fun G ↦
    ⟨⟨(encode G).length,Nat.lt_succ_of_le (Nat.le_floor (hs G))⟩,(encode G).get⟩
  let g : Bits b → Fin n → Fin n → Option ℝ := fun w ↦ decode (List.ofFn w.2)
  obtain ⟨G,bad⟩ := bound b hb f g
  have eq : g (f G) = decode (encode G) := by simp [g,f]
  refine ⟨G,?_⟩
  by_contra! ok
  apply bad
  rw [eq]
  intro x y
  rcases ok x y with ⟨hu,ha⟩|⟨d,z,hu,ha,hh⟩
  · rw [ha]
    exact hu
  · rw [ha]
    obtain ⟨l,r⟩ := abs_le.mp hh
    exact ⟨d,hu,by linarith,by linarith⟩

theorem theorem_two (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ NoCode (4/3-ε) δ := by
  obtain ⟨δ,hδ,h⟩ := four_thirds ε hε
  exact ⟨δ,hδ,lists h⟩

theorem theorem_three (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ NoCode (1+δ) (1/22-ε) := by
  obtain ⟨δ,hδ,h⟩ := one_twenty_second ε hε
  exact ⟨δ,hδ,lists h⟩

end AdditiveLB
