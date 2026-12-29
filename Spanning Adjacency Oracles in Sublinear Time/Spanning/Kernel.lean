import Spanning.Early
import Spanning.Decoder

/-! Disintegrate one accepted orientation by degree group. The conditional
law of the position is recovered by dividing the directed incidence mass by
the group's weight. -/
namespace Spanning.Sampling
open Finset
variable {n : ℕ} {I : Input n} {s : State (Vertex n)} {b L : ℕ}
  {a : Index (Vertex n)}

theorem sum_rat_div {A : Type} (S : Finset A) (f : A → ℚ) (p : ℚ) :
    ∑ x ∈ S, f x / p = (∑ x ∈ S, f x) / p := by
  simp only [div_eq_mul_inv,sum_mul]

def rowMass (I : Input n) (s : State (Vertex n)) (b L : ℕ)
    (a : Index (Vertex n)) (i : ℕ) (e : Edge n) :=
  ∑ x ∈ groups (vertices s b) I.degree i, via I s b L a e x

theorem degree_pool {x : Vertex n} (hx : x ∈ vertices s b) (I : Input n) :
    ((State.pool I.graph s b).filter fun e => x = e.1 ∨ x = e.2).card = I.degree x := by
  rw [← I.valence_eq]
  unfold valence
  congr 1
  ext e
  simp only [State.pool,mem_filter]
  have h := (mem_filter.mp hx).2
  constructor
  · exact fun t => ⟨t.1.1,t.2⟩
  · rintro ⟨g,m⟩
    refine ⟨⟨g,?_⟩,m⟩
    rcases m with rfl|rfl
    · exact Or.inl h
    · exact Or.inr h

theorem endpoint_mass (ok : Ok a (vertices s b) I.degree) (large : n ≤ 2^L)
    {x : Vertex n} (hx : x ∈ vertices s b) :
    ∑ e ∈ State.pool I.graph s b, via I s b L a e x =
      (I.degree x : ℚ) / (total (vertices s b) I.degree : ℚ) := by
  rw [sum_congr rfl (fun e (he : e ∈ State.pool I.graph s b) => via_eq ok large hx (mem_filter.mp he).1)]
  rw [← sum_filter,sum_const,nsmul_eq_mul,degree_pool hx,mul_one_div]

theorem row_total (ok : Ok a (vertices s b) I.degree) (large : n ≤ 2^L)
    {i : ℕ} (hi : i < L) :
    ∑ e ∈ State.pool I.graph s b, rowMass I s b L a i e = groupProb a L i := by
  unfold rowMass
  rw [sum_comm]
  have small : ∀ x ∈ vertices s b, I.degree x < 2^L := fun x _ =>
    (I.degree_small x).trans_le large
  rw [sum_congr rfl (fun x hx => endpoint_mass ok large (mem_group.mp hx).1)]
  rw [sum_rat_div,← Nat.cast_sum,ok.group_mass small hi]
  rfl

theorem row_nonneg (ok : Ok a (vertices s b) I.degree) (large : n ≤ 2^L)
    (i : ℕ) {e : Edge n} (he : e ∈ State.pool I.graph s b) :
    0 ≤ rowMass I s b L a i e := by
  apply sum_nonneg
  intro x hx
  rw [via_eq ok large (mem_group.mp hx).1 (mem_filter.mp he).1]
  split
  · exact one_div_nonneg.mpr (Nat.cast_nonneg _)
  · exact le_rfl

theorem regroup (I : Input n) (s : State (Vertex n)) (b L : ℕ) (a : Index (Vertex n))
    {e : Edge n} (he : e ∈ State.pool I.graph s b) :
    ∑ i ∈ indices (vertices s b) I.degree, rowMass I s b L a i e =
      raw I s b L a e := by
  unfold raw rowMass groups indices
  rw [sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem _ hx)]
  unfold support
  rw [sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases h : I.degree x ≠ 0
  · simp [h]
  have out : ¬ (x = e.1 ∨ x = e.2) := by
    intro endp
    have pos : 0 < I.degree x := by
      rw [← I.valence_eq]
      exact card_pos.mpr ⟨e,mem_filter.mpr ⟨(mem_filter.mp he).1,endp⟩⟩
    exact h pos.ne'
  simp [via,out]

end Spanning.Sampling
