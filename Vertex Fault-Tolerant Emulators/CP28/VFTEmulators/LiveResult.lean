import VFTEmulators.LiveChance
namespace VFTEmulators.Live.Input
open Finset
open scoped Classical ENNReal
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {d : ℕ}
  (X : Input V) (f : ℕ) (c : Coins V d) {a e : Sym2 V} {p : V × V}

local notation "N" => Fintype.card V
def overhead (n : ℕ) := 5*K n^3 + 3*L n
def cap (n f d : ℕ) := 264*n*f + 2116*n*d*overhead n

theorem quota_le (n : ℕ) (hf : 0 < f) : quota n f ≤ 5*f*K n^3 := by
  have h : 1 ≤ K n := pow_pos (logpos n) _
  have h1 : K n ≤ K n^2 := Nat.le_self_pow (by decide) _
  have h2 : K n^2 ≤ K n^3 := Nat.pow_le_pow_right h (by decide)
  calc
    _ ≤ K n * (K n * (f*K n + 2*f) + 2*f) := by unfold quota; gcongr <;> omega
    _ = f*K n^3 + 2*f*K n^2 + 2*f*K n := by ring
    _ ≤ _ := by nlinarith only [Nat.mul_le_mul_left f h2, Nat.mul_le_mul_left f (h1.trans h2)]

theorem cubic_to_linear {n m g : ℕ} (hd : 0 < d) (hn : 0 < n) (hg : 0 < g)
    (h : m ≤ 8*n*f ∨ m^3 ≤ 128*n^2*(d^2*(16*m+n*d*g))) :
    m ≤ 8*n*f + 64*n*d*g := by
  rcases h with h|h
  · omega
  by_contra! big
  have h0 : 64*n*d*g < m := by omega
  have h1 : 64*n*d < m := (Nat.le_mul_of_pos_right _ hg).trans_lt h0
  have h2 : n*d*g ≤ m := by nlinarith only [h0,Nat.zero_le (n*d*g)]
  have h3 : 0 < m := (Nat.mul_pos (Nat.mul_pos (by decide) hn) hd).trans h1
  have bound : m^3 ≤ (64*n*d)^2*m := calc
    _ ≤ 128*n^2*(d^2*(16*m+m)) := h.trans (by gcongr)
    _ = 2176*(n^2*d^2*m) := by ring
    _ ≤ 4096*(n^2*d^2*m) := by gcongr; norm_num
    _ = _ := by ring
  have contra := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left h1 (by decide : 2 ≠ 0)) h3
  rw [← pow_succ] at contra
  exact contra.not_ge bound

theorem combine (hf : 0 < f) (hn : 0 < N) (hd : 0 < d) (scale : N*f ≤ d^3)
    (ok : c ∉ X.unionBad f d) :
    (X.trials f c).card ≤ d^2*(16*(X.S f c).card + N*d*overhead N) ∧
    (X.S f c).card ≤ 8*N*f + 64*N*d*overhead N := by
  have lg := logpos N
  have nd : 1 ≤ N*d := Nat.mul_pos hn hd
  have q : N^2*quota N f ≤ d^2*(N*d*(5*K N^3)) := calc
    _ ≤ N^2*(5*f*K N^3) := Nat.mul_le_mul_left _ (quota_le f N hf)
    _ = N*(N*f)*(5*K N^3) := by ring
    _ ≤ N*(d^3)*(5*K N^3) := by gcongr
    _ = _ := by ring
  have all : (X.trials f c).card ≤ d^2*(16*(X.S f c).card + N*d*overhead N) := by
    apply (X.total_cap f c hf ok).trans
    refine (Nat.add_le_add_left q _).trans ?_
    rw [← mul_add,overhead,mul_add (N*d),← add_assoc]
    apply Nat.mul_le_mul_left
    have le := Nat.le_mul_of_pos_left (3*L N) nd
    omega
  refine ⟨all,cubic_to_linear f (g := overhead N) hd hn (by unfold overhead; omega) ?_⟩
  exact (X.cubic f c hf hn).imp_right fun h => h.trans (Nat.mul_le_mul_left _ all)

/-- Final size for the original weighted scan with the fixed choice function
of step, including immediate sampling after every insertion. -/
theorem algorithm1_size (hf : 0 < f) (hn : 0 < N) (hd : 0 < d) (scale : N*f ≤ d^3) :
    ∃ B : Finset (Coins V d), (N+1)^7*B.card ≤ Fintype.card (Coins V d) ∧
      (∀ c : Coins V d, Emulator X.G (algorithm1 X.G X.W f d (toss c)) (undirected X.W) f 5) ∧
      ∀ c ∉ B, (algorithm1 X.G X.W f d (toss c)).card ≤ cap N f d := by
  obtain ⟨B,hb,high⟩ := Bet.high (X.predictable f (d := d)) (by positivity) (L N)
  refine ⟨B ∪ X.unionBad f d,?_,fun w => lemma_2_2 X.G X.W f d (toss w),?_⟩
  · have l : 2*(N+1)^7 ≤ 2^L N := by
      apply le_trans _ (logbig N).le
      rw [show 8 = 7+1 by decide,pow_succ,mul_comm]
      exact Nat.mul_le_mul_left _ (by omega)
    have h := (Nat.mul_le_mul_right _ l).trans hb
    change _ ≤ Fintype.card (Coins V d) at h
    have h' := (Nat.mul_le_mul_right _ l).trans (X.few f hf hd)
    apply (Nat.mul_le_mul_left _ (card_union_le ..)).trans
    rw [mul_add]
    rw [mul_assoc] at h h'
    omega
  intro w good
  have bad := not_or.mp (mt mem_union.mpr good)
  obtain ⟨a,b⟩ := X.combine f w hf hn hd scale bad.2
  have x := high w bad.1 _ a
  have small : L N ≤ N*d*overhead N :=
    le_trans (by unfold overhead; omega : L N ≤ overhead N)
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos hn hd))
  apply (X.output_size f w).trans
  unfold cap
  nlinarith only [x,b,small]

end
end VFTEmulators.Live.Input
