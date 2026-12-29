import PathDiscrepancy.EntropyRule

/-! Scale-free external premise. Quantitative entropy lemma [51],
Proposition 4.16. Prices and tolerances are rational with common
denominators Q and L. No graph or packing assertion occurs here. -/
namespace PathDiscrepancy.Entropy
open Finset
universe u

def Quantitative (K : ℕ) : Prop :=
  ∀ {X : Type u} [DecidableEq X] (A : Finset X) (J : Finset ℕ)
    (F : ℕ → Finset (Finset X)) (Q L : ℕ) (p a : ℕ → ℕ), 0 < Q → 0 < L →
    (∀ i ∈ J, 0 < a i) →
    (∀ i ∈ J, ∀ S ∈ F i, S ⊆ A ∧
      (Q * (S.card * L^2) ≤ p i * (a i)^2 ∨
       Q * (S.card * L^2)^5 ≤ p i * ((a i)^2)^5)) →
    K * (∑ i ∈ J, (F i).card * p i) ≤ A.card * Q →
    ∃ D ⊆ A, 10 * (A \ D).card ≤ 9*A.card ∧
      ∃ c : X → Bool, ∀ i ∈ J, ∀ S ∈ F i, L * (linearAnswer D S c).natAbs ≤ a i

theorem price {H s j n : ℕ} (_hs : s ≤ H) (hj : j ≤ H) (size : n ≤ 64*16^j) :
    (256^s*2^H) * (n * (2^H)^2) ≤
        (64^5 * (256^j * weight H s j)) * (4^s * weight H s j)^2 ∨
    (256^s*2^H) * (n * (2^H)^2)^5 ≤
        (64^5 * (256^j * weight H s j)) * ((4^s * weight H s j)^2)^5 := by
  rcases le_total s j with b|b
  · left
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ size)).trans
    simp only [weight,show 256 = 2^8 by decide,show 16 = 2^4 by decide,
      show 64 = 2^6 by decide,show 4^s = (2^2)^s by rfl,← pow_mul,← pow_add]
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    omega
  right
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ size) 5)).trans
  simp only [weight,show 256 = 2^8 by decide,show 16 = 2^4 by decide,
    show 64 = 2^6 by decide,show 4^s = (2^2)^s by rfl,← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  omega

theorem discrete {K : ℕ} (ext : Quantitative.{u} K) : Rule.{u} (K*64^5) := by
  intro X _ A H s hs F size pay
  obtain ⟨D,sub,thin,c,test⟩ := ext A (range (H+1)) F (256^s*2^H) (2^H)
    (fun j => 64^5*(256^j * weight H s j)) (fun j => 4^s * weight H s j)
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
    (fun _ _ => Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.two_pow_pos _))
    (fun j hj S h => by
      have le := Nat.le_of_lt_succ (mem_range.mp hj)
      exact ⟨(size j le S h).1,price hs le (size j le S h).2⟩)
    (by
      rw [mul_assoc A.card] at pay
      apply le_trans _ pay
      rw [mul_assoc K]
      apply Nat.mul_le_mul_left
      rw [mul_sum]
      exact le_of_eq (sum_congr rfl fun j _ => by rw [mul_left_comm _ (64^5),mul_assoc (F j).card]))
  exact ⟨D,sub,thin,c,fun j hj => test j (mem_range.mpr (Nat.lt_succ_of_le hj))⟩

end PathDiscrepancy.Entropy
