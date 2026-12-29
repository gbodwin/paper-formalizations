import PartialEFT.DirectMean

namespace PartialEFT.Graph
open Finset
variable {V E : Type} [LinearOrder E] [Fintype V] [Fintype E]
  {G : Graph V E} {H : Finset E} {B : Finset (E × E)} {k f : ℕ}

/-- Lemma 4.4 at the exact rate p=8k/d. The input set may be any cover.
Only actual paths contribute to the intermediate expectations. -/
theorem lemma44_direct (hn : 0 < Fintype.card V) (hk : 0 < k) (hf : 0 < f)
    (strong : G.Strong H B (2*k)) (budget : B.card ≤ H.card*f)
    (dense : 16*(k*Fintype.card V)*f ≤ H.card)
    (S : Finset (List E))
    (cover : ∀ p, (∃ s t, G.Paths H B s t k p ∧ G.Simple s t p) → p ∈ S) :
    2*(k*Fintype.card V)*H.card^k ≤ S.card*(4*(k*Fintype.card V))^k := by
  classical
  let K := k*Fintype.card V
  let m := H.card
  have hk' : 0 < K := Nat.mul_pos hk hn
  have range : 4*K ≤ m := calc
    _ ≤ 16*K := by omega
    _ ≤ 16*K*f := Nat.le_mul_of_pos_right _ hf
    _ ≤ m := dense
  have hm : 0 < m := by omega
  obtain ⟨A,_,rate⟩ := exists_subset_card_eq
    (show 4*K ≤ (univ : Finset (Fin m)).card by simpa using range)
  let C := S.filter (fun p => ∃ s t, G.Paths H B s t k p)
  have census : ∀ p, p ∈ C ↔ ∃ s t, G.Paths H B s t k p := by
    intro p
    refine ⟨fun h => (mem_filter.mp h).2,?_⟩
    rintro ⟨s,t,h,l⟩
    exact mem_filter.mpr ⟨cover p ⟨s,t,⟨h,l⟩,h.simple strong l.le⟩,s,t,h,l⟩
  have size : ∀ p ∈ C, p.toFinset.card = k := by
    intro p m
    obtain ⟨_,_,h,l⟩ := (census p).mp m
    exact (List.toFinset_card_of_nodup h.trail).trans l
  have triple := (three_mean H B A rfl hm rate dense budget
    (fun z hz => (strong.1 z hz).2.2.ne.symm)).2.2
  have double := two_mean H B A C hn hk census triple
  have lower := double.trans (sum_le_sum fun c _ => census_le H B A C c)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hm (Fintype.card E))
  calc
    _ = (2*K*m^Fintype.card E)*m^k := by unfold K m; ring
    _ ≤ _ := Nat.mul_le_mul_right _ lower
    _ = C.card*(4*K)^k*m^Fintype.card E := by rw [total_drawn A C _ k size,rate]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (card_filter_le _ _))

theorem direct_combine (hn : 0 < Fintype.card V) (hk : 0 < k) (hf : 0 < f)
    (strong : G.Strong H B (2*k)) (budget : B.card ≤ H.card*f) (loc : Local H B f)
    (dense : 16*(k*Fintype.card V)*f ≤ H.card) :
    2*H.card^k ≤ Fintype.card V * P k f ^ (k/2) * (4*k*Fintype.card V)^k := by
  obtain ⟨S,b,c⟩ := global strong loc
  have lower := lemma44_direct hn hk hf strong budget dense S (by
    rintro p ⟨s,t,h,_⟩; exact c p ⟨s,t,h⟩)
  apply Nat.le_of_mul_le_mul_left _ hn
  calc
    _ = 2*Fintype.card V * H.card^k := by ring
    _ ≤ 2*(k*Fintype.card V)*H.card^k :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hk))
    _ ≤ _ := lower.trans (Nat.mul_le_mul_right _ b)
    _ = _ := by ring

end PartialEFT.Graph
