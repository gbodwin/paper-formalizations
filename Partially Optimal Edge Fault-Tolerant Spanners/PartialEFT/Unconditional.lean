import PartialEFT.OctagonFamily
import PartialEFT.Normalize
import PartialEFT.Budget
namespace PartialEFT.Incidence
open Finset Suzuki.Return

theorem to_window {q n r x : ℕ} (small : r ≤ 11)
    (lo : q^11 ≤ n) (hi : n ≤ 8*q^11) (a : q^r ≤ x) (b : x ≤ 8*q^r) :
    Window 8 n r x := by
  constructor
  · calc
      n^r ≤ (8*q^11)^r := Nat.pow_le_pow_left hi _
      _ = 8^r*(q^r)^11 := by rw [mul_pow,← pow_mul,← pow_mul,mul_comm 11]
      _ ≤ 8^11*x^11 := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) small)
        (Nat.pow_le_pow_left a _)
      _ = _ := by rw [mul_pow]
  · calc
      x^11 ≤ (8*q^r)^11 := Nat.pow_le_pow_left b _
      _ = 8^11*(q^11)^r := by rw [mul_pow,← pow_mul,← pow_mul,mul_comm r]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lo _)

/-- Corrected Theorem B.2 at unbounded original point counts. -/
theorem theoremB2 : B2 8 := by
  intro t
  obtain ⟨L,R,E,il,ir,ie,dl,dr,I,h⟩ := family t
  have q := field_ge t
  have u := order_data h (by omega)
  have d : fieldSize t ≤ fieldSize t^11 := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < fieldSize t) (by decide : 1 ≤ 11)
  refine ⟨L,R,E,il,ir,ie,I,le_trans (by omega : t ≤ fieldSize t) (d.trans u.points),
    to_window (by decide) u.points u.points' u.linesLower u.lines,?_,?_,u.polygons⟩
  · intro x
    refine ⟨univ.filter fun e => I.point e=x,by simp,?_⟩
    rw [h.atPoint x]
    exact to_window (by decide) u.points u.points' (by rw [pow_one]; omega)
      (by rw [pow_one]; omega)
  · intro y
    obtain ⟨s,h,a,b⟩ := u.lineSize y
    exact ⟨s,h,to_window (by decide) u.points u.points' a b⟩

theorem lower21 (t : ℕ) :
    ∃ q, t ≤ q ∧ 0 < q ∧ ∀ f : ℕ, q ≤ f →
      ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : LinearOrder E)
        (G : Graph V E), Joint V E G 8 f t :=
  joint21 ree_tits t

theorem budget21 {C : ℕ} (F : ℕ → ℕ) (mono : Monotone F) (hc : 0 < C)
    (N₀ : ℕ) (growth : ∀ N, N₀ ≤ N → N ≤ (C*F N)^11 ∧ F N ≤ N) (t : ℕ) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : LinearOrder E)
      (G : Graph V E), t ≤ Fintype.card V ∧
      ∀ H : Finset E, G.EFT (fun _ => 1) univ H (F (Fintype.card V)) 13 →
        H = univ ∧ (F (Fintype.card V))^3 * (Fintype.card V)^8 ≤
          4^3*(2*(8*(2*C)^11))^8 * H.card^7 ∧
          F (Fintype.card V)*Fintype.card V ≤ 6*H.card :=
  prescribed ree_tits F mono hc N₀ growth t

end PartialEFT.Incidence
