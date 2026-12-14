import OnlineReachabilityPreservers.RafflePairs

/-! Clip the different path partitions at a common width. The shared
seed allows the readings of a color to be correlated across paths. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Raffle
open Finset SharedBins
variable {V I Ω : Type*} [DecidableEq V] [Fintype Ω] [Nonempty Ω]
  {q u : I → ℕ} {c : ∀ i, Ω → Fin (q i)}

variable {T : Type*} [Fintype T] [Fintype I] [Fintype V] {D : ℕ}
  (j : T → I) (x y : T → V)

theorem tenth (X : I → Finset V) (ok : Balanced c u) (ne : ∀ t, x t ≠ y t) (big : 30 ≤ D)
    (fit : ∀ i, (X i).card ≤ q i*D) :
    ∃ f : V → Ω, 10*Fintype.card Ω*((∑ i, waste (X i) (c i ∘ f) D) + hits j x y c f) ≤
      Fintype.card Ω*(∑ i, (X i).card) + 10*∑ t, u (j t) := by
  let Q := Fintype.card Ω
  have pos : 0 < Q := Fintype.card_pos
  obtain ⟨f,cost⟩ := together j x y X ok ne
  have bound (i) : 20*Q*waste (X i) (c i ∘ f) D + u i*(X i).card^2 ≤
      Q*squares (X i) (c i ∘ f) + Q*(X i).card := by
    have eq : Q = u i * q i := ok.size i
    have room := Nat.pos_of_mul_pos_left (pos.trans_eq eq)
    have b := Nat.mul_le_mul_left (u i) (estimate (s := 5) (X i) (c i ∘ f) room big (fit i))
    rw [eq]
    convert b using 1 <;> ring
  have charge := sum_le_sum (s := univ) fun i _ => bound i
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at charge
  rw [sum_add_distrib,← mul_sum] at cost
  refine ⟨f,?_⟩
  unfold Q at *
  nlinarith only [charge,cost]

theorem clipped (X : I → Finset V) (ok : Balanced c u) (ne : ∀ t, x t ≠ y t) (big : 30 ≤ D) :
    ∃ (f : V → Ω) (Y : I → Finset V), (∀ i, Y i ⊆ X i) ∧
      (∀ i b, load (Y i) (c i ∘ f) b ≤ D) ∧
      9*Fintype.card Ω*(∑ i, min (q i*D) (X i).card) + 10*Fintype.card Ω*hits j x y c f ≤
        10*Fintype.card Ω*(∑ i, (Y i).card) + 10*∑ t, u (j t) := by
  choose B sub cnt using fun i => exists_subset_card_eq (s := X i) (min_le_right (q i*D) _)
  obtain ⟨f,cost⟩ := Raffle.tenth j x y B ok ne big (fun i => by rw [cnt]; exact min_le_left ..)
  choose Y part cap size using fun i => clip (B i) (c i ∘ f) D
  refine ⟨f,Y,fun i => (part i).trans (sub i),cap,?_⟩
  have totalY := sum_congr (s₁ := univ) rfl fun i _ => size i
  rw [sum_add_distrib] at totalY
  simp only [cnt] at totalY cost
  nlinarith only [cost,congrArg (Fintype.card Ω * ·) totalY]

end OnlineReachabilityPreservers.Raffle
