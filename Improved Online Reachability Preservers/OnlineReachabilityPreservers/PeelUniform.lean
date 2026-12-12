import OnlineReachabilityPreservers.PeelFrozen

/-! Numerical sufficient conditions using uniform sampling. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Peel
open Finset
variable {n p k s r : ℕ} {half : Bool} {rows : Fin p → List (Fin n)}

def Covered (half : Bool) (k : ℕ) (rows : Fin p → List (Fin n)) (size rate : ℕ) : Prop :=
  let M := ∑ i, (rows i).length
  ∃ C : Finset (Finset (Fin p × Fin n)), C.card ≤ rate*M ∧
    (∀ c ∈ C, c.card = size) ∧
    ∀ e ∈ fixedSets half k rows (4*M/n) (4*M/p), ∃ c ∈ C, c ⊆ e

theorem Covered.of_count
    (few : let M := ∑ i, (rows i).length
           (fixedSets half k rows (4*M/n) (4*M/p)).card ≤ r*M)
    (large : let M := ∑ i, (rows i).length
             ∀ e ∈ fixedSets half k rows (4*M/n) (4*M/p), s ≤ e.card) :
    Covered half k rows s r := by
  classical
  let M := ∑ i, (rows i).length
  let E := fixedSets half k rows (4*M/n) (4*M/p)
  have pick (e : E) : ∃ c ⊆ e.val, c.card = s :=
    le_card_iff_exists_subset_card.mp (large _ e.property)
  choose c sub size using pick
  refine ⟨E.attach.image c,card_image_le.trans (by rw [card_attach]; exact few),?_,?_⟩
  · intro a ha
    obtain ⟨e,_,rfl⟩ := mem_image.mp ha
    exact size e
  intro e he
  exact ⟨c ⟨e,he⟩,mem_image_of_mem _ (mem_attach _ _),sub ⟨e,he⟩⟩

theorem Covered.uniform (cover : Covered half k rows (s+1) r) (ss : ∀ i, (rows i).Nodup)
    (a b : ℕ) (pos : 0 < b) (rate : a ≤ b)
    (room : 4*b^(s+1)+7*r*a^(s+1) ≤ 7*b^s*a) : FixedTest half k rows := by
  obtain ⟨C,few,size,hit⟩ := cover
  refine ⟨b,s,fun _ => a,C,pos,fun _ => rate,fun c h => card_pos.mp (by rw [size c h];omega),hit,?_⟩
  have cost : charge (fun _ => a) b s C = C.card*a^(s+1) := by
    unfold charge
    rw [← smul_eq_mul,← sum_const]
    exact sum_congr rfl fun c hc => by simp [prod_const,size c hc]
  unfold Pays
  rw [cost,sum_const,smul_eq_mul,pieceIncidences_card ss]
  apply le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 7 (Nat.mul_le_mul_right _ few)) _)
  exact (by convert Nat.mul_le_mul_right (∑ i, (rows i).length) room using 1 <;> ring)

theorem Covered.twelve (cover : Covered half k rows 12 15) (ss : ∀ i, (rows i).Nodup) :
    FixedTest half k rows :=
  cover.uniform ss 5 8 (by decide) (by decide) (by decide)

theorem Covered.sixteen (cover : Covered half k rows 16 101) (ss : ∀ i, (rows i).Nodup) :
    FixedTest half k rows :=
  cover.uniform ss 3 5 (by decide) (by decide) (by decide)

end OnlineReachabilityPreservers.Peel
