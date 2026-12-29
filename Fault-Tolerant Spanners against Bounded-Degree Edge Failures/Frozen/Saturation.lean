prelude
import Consequence
namespace Girth
open JointCover
variable {n N k q f t : Nat} {G H : List (Edge N)}

theorem reflexive (G : List (Edge N)) (f : Nat) (ht : 0 < t) :
    FaultSpanner id G G f t := by
  refine ⟨fun _ h => h,?_⟩
  intro F _ _ x y u p
  exact Host.enlarge (fun _ h => h) (Nat.le_mul_of_pos_right u ht) p

theorem square_bound (hs : Simple G) : G.length ≤ N*N := by
  simpa using simple_size (phys := id) (List.mem_finRange (n := N)) (fun _ _ h => h)
    G hs.distinct

/-- For any proposed reciprocal constant one can choose f so large
that no simple graph of this order has the unsaturated lower bound. -/
theorem overflow (hk : 2 ≤ k) (hN : 0 < N) (q : Nat) :
    ∃ f : Nat, N < f ∧ ∀ G : List (Edge N), Simple G →
      ∃ H, FaultSpanner id G H f (2*k-1) ∧
        (q*H.length)^k < f^(k-1)*N^(k+1) := by
  let f := (q*(N*N))^k+N+1
  refine ⟨f,by unfold f; omega,?_⟩
  intro G hs
  refine ⟨G,reflexive G f (by omega),?_⟩
  have h1 := Nat.pow_le_pow_left (Nat.mul_le_mul_left q (square_bound hs)) k
  have h2 : f ≤ f^(k-1) := by
    simpa using Nat.pow_le_pow_right (n := f) (by unfold f; omega) (by omega : 1 ≤ k-1)
  have h3 : (q*G.length)^k < f := by unfold f; omega
  exact Nat.lt_of_lt_of_le h3 (Nat.le_trans h2 (Nat.le_mul_of_pos_right _ (Nat.pow_pos hN)))

/-- At f at least half the order a single original edge suffices,
without a conjectured dense graph. -/
theorem large_faults (hN : 2 ≤ N) (hf : N/2 ≤ f) (hk : 0 < k) :
    ∃ B : List (Edge N), Simple B ∧ Forced B f (2*k-1) ∧
      ∀ H, FaultSpanner id B H f (2*k-1) → N*N ≤ 9*H.length := by
  obtain ⟨G,hs,hg,hb⟩ := trivial_base (n := 2) (q := 4) (by decide) hk (by decide)
  have hm : 1 ≤ G.length := by
    by_cases hz : G.length = 0
    · rw [hz,Nat.mul_zero,Nat.zero_pow hk] at hb
      exact False.elim (Nat.not_le_of_lt (Nat.pow_pos (by decide : 0 < 2)) hb)
    · exact Nat.pos_of_ne_zero hz
  clear hb
  obtain ⟨B,hB,he,hF⟩ := finite_7_1 (by decide : 0 < 2) (by omega : 0 < N/2)
    (Nat.mul_div_le N 2) hf hk hs hg
  refine ⟨B,hB,hF,?_⟩
  intro H sp
  have hh := (compulsory_size hB hF sp).1
  rw [he] at hh
  have hd : N ≤ 3*(N/2) := by omega
  apply Nat.le_trans (Nat.mul_le_mul hd hd)
  rw [Nat.mul_mul_mul_comm]
  exact Nat.mul_le_mul_left 9 (Nat.le_trans (Nat.le_mul_of_pos_left _ hm) hh)

theorem stretch_one : Eventually 1 := by
  refine ⟨9,2,by decide,?_⟩
  intro n hn
  obtain ⟨B,hB,_,h⟩ := large_faults hn (Nat.le_refl _) (by decide : 0 < 1)
  have hb := h B (reflexive B _ (by decide))
  refine ⟨B,hB,?_,?_⟩
  · intro e a h
    have := h.2.2.2
    omega
  · simpa [Nat.pow_two] using hb

theorem unconditional_one (hN : 2 ≤ N) (hf : 0 < f) :
    ∃ B : List (Edge N), Simple B ∧ Forced B f 1 ∧
      ∀ H, FaultSpanner id B H f 1 → N*N ≤ 9*H.length := by
  obtain ⟨B,hB,_,hb⟩ := large_faults hN (Nat.le_refl _) (by decide : 0 < 1)
  have hg : Above B (2*1) := by
    intro e a ha
    have := ha.2.2.2
    omega
  obtain ⟨C,hC,he,hF⟩ := finite_7_1 (by omega : 0 < N) (by decide : 0 < 1)
    (by simp : N*1 ≤ N) hf (by decide : 0 < 1) hB hg
  refine ⟨C,hC,hF,?_⟩
  intro H sp
  have he' := (compulsory_size hC hF sp).1
  rw [he] at he'
  exact Nat.le_trans (hb B (reflexive B _ (by decide))) (Nat.mul_le_mul_left 9 (by simpa using he'))
end Girth
