import PathDiscrepancy.Sylvester
import PathDiscrepancy.LadderRows
/-! Appendix A. The linear-size family uses n = 2^(2r+6), with n
columns. Every edge signing produces an absolute path sum ≥ 2^r.
The companion vertex path reads the identical sum. -/
namespace PathDiscrepancy.Ladder
open Finset Hadamard

theorem hadamard_rows {n : ℕ} {H : ℕ → ℕ → Bool} (h : Normal n H)
    {d : ℕ} (size : 4*d^2 ≤ n-1) :
    hard n ((range n).image (block n H)) d := by
  intro c
  let M := fun i => (linearAnswer (range n) (block n H i) c).natAbs
  obtain ⟨i,hi,maxi⟩ := exists_max_image (range n) M
    ⟨0,mem_range.mpr h.pos⟩
  have bound : RMS.squares (range n) (block n H) (range n) c ≤ n*(M i)^2 := by
    calc
      _ ≤ ∑ _ ∈ range n, (M i)^2 := sum_le_sum fun j hj => Nat.pow_le_pow_left (maxi _ hj) _
      _ = _ := by simp
  have low := (Nat.mul_le_mul_left n size).trans
    ((h.mass c).trans (Nat.mul_le_mul_left 4 bound))
  rw [show 4*(n*(M i)^2) = n*(4*(M i)^2) by ring] at low
  have sq := Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left low h.pos) (by decide : 0 < 4)
  have dm : d ≤ M i := by
    by_contra! bad
    exact (Nat.pow_lt_pow_left bad (by decide : 2 ≠ 0)).not_ge sq
  refine ⟨_,mem_image_of_mem _ hi,?_⟩
  rw [← Int.natCast_natAbs]
  exact Int.ofNat_le.mpr dm

theorem linear (r : ℕ) :
    let n := 2^(2*r+6)
    ∃ F : Finset (Finset ℕ), F.card ≤ n ∧ (family n F).card ≤ 2*(n+1) ∧
      ∀ c : Sym2 V → Bool, ∃ p ∈ family n F, (Edges.edges p).IsChain line ∧
        (Edges.edges p).Nodup ∧ (2:ℤ)^r ≤ |∑ e ∈ Edges.row p, sign (c e)| := by
  let n := 2^(2*r+6)
  obtain ⟨H,h⟩ := powers (2*r+6)
  let F := (range n).image (block n H)
  have bound : F.card ≤ n := card_image_le.trans (card_range n).le
  have large : 4*(2*2^r)^2 ≤ n-1 := by
    have eq : n = 64*(2^r)^2 := by
      unfold n
      rw [pow_add,show 2*r = r*2 by omega,pow_mul]
      ring
    have pos : 0 < (2^r)^2 := Nat.pow_pos (Nat.two_pow_pos r)
    rw [mul_pow]
    omega
  refine ⟨F,bound,(size n F).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right bound 1)),?_⟩
  intro c
  obtain ⟨p,hp,chain,nd,lb⟩ := embed (hadamard_rows h large) c
  refine ⟨p,hp,chain,nd,?_⟩
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at lb
  omega

end PathDiscrepancy.Ladder
