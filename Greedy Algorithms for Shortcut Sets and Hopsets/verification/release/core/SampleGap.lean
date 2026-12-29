import SamplePath
namespace SamplePath
open GreedyShortcuts KernelSamplingBalance

theorem lower (n B : ℕ) (hn : 0 < n)
    (hk : (parameter n B)^3 ≤ logarithm n*n) (hB : 5 ≤ B) (hs : B < n) :
    (logarithm n)^2 ≤ (RawGeneralGreedy.output (path n) B).card + 3 := by
  let b := parameter n B
  let x := (RawGeneralGreedy.kernelOutput (path n) b).card+3
  let L := logarithm n
  let t := 2*radius n b+2
  have hl : 0 < L := Nat.zero_lt_succ _
  have hc : (2*L)^3 ≤ b^3 := Nat.pow_le_pow_left
    (Nat.le_trans (by omega : 2*L ≤ 8+2*L) (Nat.le_max_left _ _)) 3
  have he : 6*L*n*L^2 ≤ 6*L*n*x := calc
    _ ≤ n*(2*L)^3 := by nlinarith [Nat.zero_le (n*L^3)]
    _ ≤ n*b^3 := Nat.mul_le_mul_left n hc
    _ ≤ (t*x)*b^3 := Nat.mul_le_mul_right _ (obstruction n b hn)
    _ = t*b^3*x := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (scale n b hk)
  unfold RawGeneralGreedy.output
  dsimp only
  rw [ite_eq_right (by omega : ¬ n ≤ B),ite_eq_left hB,ite_eq_left hk]
  exact Nat.le_of_mul_le_mul_left he (by positivity)

def size (k : ℕ) := 2^(k+20)
def target (k : ℕ) := 2^(k+19)

theorem log_size (k : ℕ) : logarithm (size k) = 2*k+41 := by
  rw [logarithm,size,← pow_mul,Nat.log_pow (by decide)]
  omega

theorem large (k : ℕ) : 27*(2*k+41)^2 ≤ size k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have he : size (k+1) = size k * 2 := pow_succ 2 (k+20)
    rw [he]
    nlinarith [Nat.zero_le k, Nat.zero_le (k^2)]

theorem regime (k : ℕ) : (parameter (size k) (target k))^3 ≤ logarithm (size k)*size k := by
  let L := logarithm (size k)
  have hl : 41 ≤ L := by unfold L; rw [log_size]; omega
  have hb : 0 < target k := by unfold target; positivity
  have he : size k = target k * 2 := pow_succ 2 (k+19)
  have hsq : Nat.sqrt (42*L*size k/target k) < 3*L := by
    rw [Nat.sqrt_lt,Nat.div_lt_iff_lt_mul hb,he]
    have : 84*L < 3*L*(3*L) := by nlinarith
    convert Nat.mul_lt_mul_of_pos_right this hb using 1
    ring
  have hu : parameter (size k) (target k) ≤ 3*L := max_le (by change 8+2*L ≤ _;omega) hsq
  have ht : 27*L^2 ≤ size k := by unfold L; rw [log_size]; exact large k
  exact (Nat.pow_le_pow_left hu 3).trans (by
    rw [show (3*L)^3 = L*(27*L^2) by ring]; exact Nat.mul_le_mul_left L ht)

theorem family (k : ℕ) :
    size k = 2*target k ∧ 5 ≤ target k ∧
    (2*k+41)^2 ≤ (RawGeneralGreedy.output (path (size k)) (target k)).card + 3 := by
  have he : size k = 2*target k := by rw [Nat.mul_comm]; exact pow_succ 2 (k+19)
  have hb : 5 ≤ target k :=
    (by decide : 5 ≤ 2^19).trans (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨he,hb,?_⟩
  rw [← log_size]
  exact lower _ _ (by omega) (regime k) hb (by omega)

theorem unbounded (C K : ℕ) : ∃ k ≥ K,
    C*logarithm (size k) < (RawGeneralGreedy.output (path (size k)) (target k)).card := by
  refine ⟨C+K,by omega,?_⟩
  rw [log_size]
  nlinarith [(family (C+K)).2.2]
end SamplePath
