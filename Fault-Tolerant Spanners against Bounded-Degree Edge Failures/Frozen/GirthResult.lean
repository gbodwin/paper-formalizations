prelude
import Ordinary

namespace Girth
open JointCover
variable {k n N c q f n₀ : Nat}

/-- Dense orders can have bounded multiplicative gaps. -/
def NearOrders (k c q n₀ : Nat) :=
  ∀ m, n₀ ≤ m → ∃ n, 0 < n ∧ n ≤ m ∧ m ≤ c*n ∧ Dense k n q

theorem nearby (hk : 0 < k) (hN : 2 ≤ N) (hf : 0 < f)
    (h : ∀ m, 2 ≤ m → ∃ n, 0 < n ∧ n ≤ m ∧ m ≤ c*n ∧ Dense k n q) :
    Lower k N f (12*((c*c)*q)) := by
  obtain ⟨d,m,hd,hdf,hm,hspace,hf',hN'⟩ := pack hN hf
  obtain ⟨n,hn,hle,hnear,G,hs,hg,hb⟩ := h m hm
  have hnd := Nat.le_trans (Nat.mul_le_mul_right d hle) hspace
  obtain ⟨B,hB,he,hF⟩ := finite_7_1 hn hd hnd hdf hk hs hg
  have hc : 0 < c := by
    by_cases hz : c = 0
    · simp [hz] at hnear; omega
    · exact Nat.pos_of_ne_zero hz
  have hm' : m^(k+1) ≤ ((c*c)*q*G.length)^k := by
    apply Nat.le_trans (Nat.pow_le_pow_left hnear _)
    rw [Nat.mul_pow, Nat.mul_assoc (c*c), Nat.mul_pow (c*c)]
    apply Nat.mul_le_mul _ hb
    rw [← Nat.pow_two,← Nat.pow_mul]
    exact Nat.pow_le_pow_right hc (by omega)
  refine ⟨B,hB,hF,?_⟩
  intro H sp
  have hl := (compulsory_size hB hF sp).1
  rw [he] at hl
  exact pad_bound hk hf' hN' (Nat.le_trans (scale hk hm' d)
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hl) k))

theorem bounded_gaps_7_1 (hk : 0 < k) (hN : 2 ≤ N) (hf : 0 < f)
    (hc : 0 < c) (h : NearOrders k c q n₀) :
    Lower k N f (12*((c*c)*max q (n₀*n₀))) := by
  apply nearby hk hN hf
  intro m hm
  by_cases ho : n₀ ≤ m
  · obtain ⟨n,hn,hl,he,G,hs,hg,hb⟩ := h m ho
    exact ⟨n,hn,hl,he,G,hs,hg,Nat.le_trans hb (Nat.pow_le_pow_left
      (Nat.mul_le_mul_right _ (Nat.le_max_left _ _)) _)⟩
  · have hmn : m ≤ n₀ := by omega
    exact ⟨m,by omega,Nat.le_refl _,Nat.le_mul_of_pos_left _ hc,
      trivial_base hm hk (Nat.le_trans (Nat.mul_le_mul hmn hmn) (Nat.le_max_right _ _))⟩

/-- Theorem 1.10's optimality assertion, conditional on the indicated
size estimate at stretch 2k-1 and the dense girth conjecture. -/
theorem optimality_1_10 (hc : Conjecture) (k : Nat) (hk : 0 < k) :
    ∃ Q : Nat, 0 < Q ∧ ∀ N f A, 2 ≤ N → 0 < f → f ≤ N → Upper N f k A →
      ∃ B : List (Edge N), Simple B ∧ Forced B f (2*k-1) ∧
        ∀ G : List (Edge N), Simple G → ∃ H, FaultSpanner id G H f (2*k-1) ∧
          ∀ D, FaultSpanner id B D f (2*k-1) → H.length ≤ A*Q*D.length := by
  obtain ⟨Q,hQ,h⟩ := saturated_7_1 hc k hk
  exact ⟨Q,hQ,fun _ _ _ hN hf hfn up => optimal hk hfn (h _ _ hN hf) up⟩
end Girth
