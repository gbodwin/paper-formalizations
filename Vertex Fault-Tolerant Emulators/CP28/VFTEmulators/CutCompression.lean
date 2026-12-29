import VFTEmulators.CutLocalOutput
namespace VFTEmulators.Record
open Live Finset
open scoped Classical
noncomputable section
variable {V P J : Type} [DecidableEq V] [Fintype V] {k f L r d : ℕ}

/-- All lengths, all possible cut_spanner sizes, and all packed records.
The bound on the number of cut_input vertices uses one extra symbol for padding. -/
theorem cut_simultaneous (X : Input V) (b : ℕ) (hd : 0 < d) (hf : 0 < f)
    (hl : Fintype.card V+1 ≤ 2^L) (hk : k ≤ Fintype.card V) :
    ∃ E : Finset (Length.Tape V d k), 2^(9*L)*E.card ≤ Fintype.card (Length.Tape V d k) ∧
      ∀ t ∉ E, ∀ m ≤ Fintype.card V * Fintype.card V,
        ∀ C ∈ book V f k L m, ∀ i : Fin k,
        Length.cut_accurate X f k b (Length.full hd t) (t i) C →
        (Length.cut_offer X f k b (Length.full hd t) (t i) (Length.cut_screen X k C)).card <
          d^i.val*(m/(2048*k^2)+12*L) := by
  let N := Fintype.card V
  let M := Fintype.card (Length.Tape V d k)
  let Z (m : ℕ) (i : Fin k) :=
    Length.cut_overflow X f b hd i (book V f k L m) (m/(2048*k^2)+12*L)
  have row (m) (i : Fin k) : 2^(12*L)*(Z m i).card ≤ M := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(m/(2048*k^2)) by positivity)
    rw [← mul_assoc,← pow_add]
    exact (Length.cut_uniform X f b hd i _ _).trans
      (Nat.mul_le_mul_right _ (bookSize _ hf hl))
  let D := range (N*N+1) ×ˢ (univ : Finset (Fin k))
  let A := fun x : ℕ × Fin k => Z x.1 x.2
  have cut_count : D.card ≤ 2^(3*L) := by
    rw [card_product,card_univ,card_range,Fintype.card_fin,mul_comm 3,pow_mul]
    exact (show (N*N+1)*k ≤ (N+1)^3 by
      have h : k ≤ N := hk
      nlinarith [Nat.mul_le_mul_left (N*N+1) h]).trans (Nat.pow_le_pow_left hl _)
  refine ⟨D.biUnion A,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(3*L) by positivity)
    rw [← mul_assoc,← pow_add,show 3*L+9*L=12*L by omega]
    refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
    rw [mul_sum]
    have h := sum_le_sum (s := D) (fun x _ => row x.1 x.2)
    rw [sum_const,smul_eq_mul] at h
    exact h.trans (Nat.mul_le_mul_right _ cut_count)
  intro t ok m hm C hc i trueCode
  apply lt_of_not_ge
  intro many
  apply ok
  exact mem_biUnion.mpr ⟨(m,i),mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hm),
    mem_univ _⟩,mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,C,hc,trueCode,many⟩⟩⟩
end
end VFTEmulators.Record
