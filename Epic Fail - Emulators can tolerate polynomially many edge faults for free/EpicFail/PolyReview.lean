import EpicFail.PolyOdd
import EpicFail.Statements
namespace EpicFail.Odd
variable {V : Type} [DecidableEq V] [Fintype V]

theorem poly_all (E : Edges V) (w : Weight V) (simple : ∀ x, s(x,x) ∉ E)
    (f h : ℕ) : ∃ H ⊆ E, EFT E H w f (2*(2*h+1)-1) ∧
      Size (Fintype.card V) f (2*h+1) (h+1) (2*polyFactor h) H.card := by
  classical
  let n := Fintype.card V
  let k := 2*h+1
  have pos : 0 < k := by unfold k; omega
  have ex : ∃ b, Budget n f k (h+1) b := by
    let z := n^(k+1) + n^(k+3)*f^k + n^(k+2)*f^(h+1) + n*f
    refine ⟨z,?_,?_,?_,by unfold z; omega⟩
    all_goals exact le_trans (by unfold z; omega) (Nat.le_self_pow (by omega) z)
  let b := Nat.find ex
  obtain ⟨H,sub,eft,hb⟩ := poly_emulator E w simple (Nat.find_spec ex)
  change H.card ≤ polyFactor h*b at hb
  refine ⟨H,sub,eft,?_⟩
  change Size n f k (h+1) (2*polyFactor h) H.card
  by_cases low : b ≤ 1
  · left
    by_cases zero : n = 0
    · have hz : H.card ≤ n^2 := Two.simple_size _
      simp [zero] at hz
      simp [hz,zero_pow pos.ne']
    have up : H.card ≤ 2*polyFactor h :=
      hb.trans (by rw [mul_comm]; exact Nat.mul_le_mul_right _ (by omega))
    exact (Nat.pow_le_pow_left up _).trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _))
  have fail : ¬ Budget n f k (h+1) (b-1) := Nat.find_min ex (show b-1 < b by omega)
  have le : H.card ≤ 2*polyFactor h*(b-1) := hb.trans (by
    rw [mul_comm 2, mul_assoc]; exact Nat.mul_le_mul_left _ (by omega))
  have aux : ∀ i z : ℕ, ¬z ≤ (b-1)^i → H.card^i ≤ (2*polyFactor h)^i*z := by
    intro i z bad
    refine (Nat.pow_le_pow_left le _).trans ?_
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (le_of_not_ge bad)
  unfold Budget at fail
  by_cases h1 : n^(k+1) ≤ (b-1)^k
  · by_cases h2 : n^(k+3)*f^k ≤ (b-1)^(k+2)
    · by_cases h3 : n^(k+2)*f^(h+1) ≤ (b-1)^(k+1)
      · exact .inr (.inr (.inr (le.trans (Nat.mul_le_mul_left _
          (le_of_not_ge fun h4 => fail ⟨h1,h2,h3,h4⟩)))))
      · exact .inr (.inr (.inl (aux _ _ h3)))
    · exact .inr (.inl (aux _ _ h2))
  · exact .inl (aux _ _ h1)

end EpicFail.Odd
namespace EpicFail.Review
open EpicFail.Bounds
variable {V : Type} [DecidableEq V] [Fintype V] {k : ℕ}

theorem one_four_poly (E : Edges V) (hs : ∀ x, s(x,x) ∉ E) (w : Weight V) (f : ℕ)
    (odd : _root_.Odd k) :
    let n := (Fintype.card V : ℝ)
    ∃ H ⊆ E, ∃ ht : ∀ x, s(x,x) ∉ H,
      WalkEFT E H hs ht w f (2*k-1) ∧
      (H.card : ℝ) ≤ (↑(2*Odd.polyFactor (k/2) : ℕ) : ℝ) *
        (n^(1+1/(k : ℝ)) + n^(1+1/((k : ℝ)+2))*(f : ℝ)^((k : ℝ)/(k+2)) +
          n^(1+1/((k : ℝ)+1))*(f : ℝ)^(1/2 : ℝ) + n*f) := by
  obtain ⟨h,rfl⟩ := odd
  obtain ⟨H,sub,eft,cap⟩ := Odd.poly_all E w hs f h
  rw [show (2*h+1)/2 = h by omega]
  exact ⟨H,sub,fun x hx => hs x (sub hx),(walk_iff _ _).mpr eft,odd_bound cap⟩

end EpicFail.Review
