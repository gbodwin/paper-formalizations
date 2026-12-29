import VFTEmulators.FanChart
namespace VFTEmulators.Gadget
open Finset N FilterFan
open scoped Classical ENNReal
noncomputable section
variable {m p : ℕ} (J : Net m) (R : Finset (Coin (N m p)))

def slots {D : Type} (s : ℕ) (q : Coin D) := s^tax q
theorem shapeTax (q : Coin (N m p)) : tax q = tax (shape q) := by
  obtain ⟨_,_,_,_|_⟩ := q <;> rfl
theorem chartTotal {s : ℕ} (hs : 0 < s) (eq : m = s^40) (cap : Cap J (s^5))
    {S : Finset (Coin (N m p))} (sub : S ⊆ potential J p) (b : ℕ)
    (lim : ∀ q ∈ S, expo (shape q) ≤ b) : ∑ q ∈ S, slots s q ≤ 11000*s^b := by
  have sz : Fintype.card (Coin Role) = 11000 := by
    have h : Fintype.card Role = 10 := by decide +kernel
    simp [Coin,h]
  rw [← sum_fiberwise S shape (slots s),← sz,← card_univ,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i _
  let F := S.filter fun q => shape q = i
  by_cases g : F.Nonempty
  · obtain ⟨q,h⟩ := g
    obtain ⟨a,e⟩ := mem_filter.mp h
    have l := lim q a;rw [e] at l
    have small : F ⊆ chart J p i := by
      intro z hz
      obtain ⟨u,b⟩ := mem_filter.mp hz
      rw [← b]
      exact covered J (sub u)
    have f : ∑ q ∈ F, slots s q = ∑ _q ∈ F, s^tax i := by
      apply sum_congr rfl
      intro y hy
      rw [slots,shapeTax,(mem_filter.mp hy).2]
    change ∑ q ∈ F, slots s q ≤ _
    rw [f,sum_const,smul_eq_mul]
    exact (Nat.mul_le_mul_right _ (card_le_card small)).trans
      ((chartBound J eq cap i).trans (Nat.pow_le_pow_right hs l))
  change ∑ q ∈ F, slots s q ≤ _
  rw [not_nonempty_iff_eq_empty.mp g,sum_empty];omega

def banned (p : ℕ) := (potential J p).filter fun q => bad (shape q)
def cross (p : ℕ) := (potential J p).filter fun q => xy (shape q)
theorem overall {s : ℕ} (hs : 0 < s) (eq : m = s^40) (cap : Cap J (s^5)) :
    ∑ q ∈ potential J p, slots s q ≤ 11000*s^122 :=
  chartTotal J hs eq cap (Subset.refl _) _ fun _ g => (limits J g).1
theorem banSum {s : ℕ} (hs : 0 < s) (eq : m = s^40) (cap : Cap J (s^5)) :
    ∑ q ∈ banned J p, slots s q ≤ 11000*s^82 :=
  chartTotal J hs eq cap (filter_subset ..) _ fun _ g =>
    (limits J (mem_filter.mp g).1).2.1 (mem_filter.mp g).2
theorem crossSum {s : ℕ} (hs : 0 < s) (eq : m = s^40) (cap : Cap J (s^5)) :
    ∑ q ∈ cross J p, slots s q ≤ 11000*s^85 :=
  chartTotal J hs eq cap (filter_subset ..) _ fun _ g =>
    ((limits J (mem_filter.mp g).1).2.2 (mem_filter.mp g).2).1

end
end VFTEmulators.Gadget
