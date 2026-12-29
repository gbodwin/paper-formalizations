import VFTEmulators.Bias
namespace VFTEmulators.Live.Input
open Finset
open scoped Classical ENNReal
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {d : ℕ}
  (X : Input V) (f : ℕ) (c : Coins V d) {a e : Sym2 V} {p : V × V}

open Law
local notation "N" => Fintype.card V
variable (μ : Coin 4)
def unlucky (d m : ℕ) :=
  univ.biUnion fun b : Code V f m =>
    Law.misses (d^2) (X.marked f b (d := 2)) (16*m+(L N+L N))
def exceptions (d : ℕ) := (range (N*N+1)).biUnion (X.unlucky f d)

theorem probability (hf : 0 < f) (hd : 0 < d) (lower : 1/((d^2:ℕ):ℝ) ≤ μ.p 0) :
    2^L N * prob μ (X.exceptions f d) ≤ 1 := by
  refine Law.collect _ _ (k := L N) ?_ ?_
  · rw [card_range]
    apply le_trans _ (logbig N).le
    exact le_trans (by nlinarith : N*N+1 ≤ (N+1)^2)
      (Nat.pow_le_pow_right (by omega) (by decide))
  intro m
  refine Law.collect _ _ (k := 16*m) ?_ ?_
  · rw [card_univ]; exact codeSize f m hf
  intro b
  exact Law.low μ (X.known f b (d := 2)) (by positivity) lower _

theorem count_exact (w : Coins V 2) (hf : 0 < f) (ok : w ∉ X.exceptions f d) :
    (X.trials f w).card ≤ d^2*(16*(X.S f w).card + 2*L N) + N^2*quota N f := by
  obtain ⟨b,miss,cover⟩ := X.certificate f w hf
  apply (X.leftOver f w b cover).trans
  apply Nat.add_le_add_right
  apply le_of_not_gt
  intro high
  rw [two_mul] at high
  apply ok
  exact mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le (Dual.graph_order (X.S f w))),
    mem_biUnion.mpr ⟨b,mem_univ _,mem_filter.mpr ⟨mem_univ _,high.le,miss⟩⟩⟩

theorem exact_bounds (w : Coins V 2) (hf : 0 < f) (hn : 0 < N) (hd : 0 < d)
    (scale : N*f ≤ d^3) (ok : w ∉ X.exceptions f d) :
    (X.trials f w).card ≤ d^2*(16*(X.S f w).card + N*d*overhead N) ∧
    (X.S f w).card ≤ 8*N*f + 64*N*d*overhead N := by
  have lg := logpos N
  have nd : 1 ≤ N*d := Nat.mul_pos hn hd
  have q : N^2*quota N f ≤ d^2*(N*d*(5*K N^3)) := calc
    _ ≤ N^2*(5*f*K N^3) := Nat.mul_le_mul_left _ (quota_le f N hf)
    _ = N*(N*f)*(5*K N^3) := by ring
    _ ≤ N*(d^3)*(5*K N^3) := by gcongr
    _ = _ := by ring
  have all : (X.trials f w).card ≤ d^2*(16*(X.S f w).card + N*d*overhead N) := by
    apply (X.count_exact f w hf ok).trans
    refine (Nat.add_le_add_left q _).trans ?_
    rw [← mul_add,overhead,mul_add (N*d),← add_assoc]
    apply Nat.mul_le_mul_left
    have le := Nat.le_mul_of_pos_left (3*L N) nd
    omega
  refine ⟨all,cubic_to_linear f (g := overhead N) hd hn (by unfold overhead;omega) ?_⟩
  exact (X.cubic f w hf hn).imp_right fun h => h.trans (Nat.mul_le_mul_left _ all)

def exactCap (n f d : ℕ) := 1032*n*f + 8272*n*d*overhead n

theorem weighted (hf : 0 < f) (hn : 0 < N) (hd : 0 < d) (scale : N*f ≤ d^3)
    (lower : 1/((d^2:ℕ):ℝ) ≤ μ.p 0) (upper : μ.p 0 ≤ 4/((d^2:ℕ):ℝ)) :
    ∃ B : Finset (Coins V 2), ((N:ℝ)+1)^7 * prob μ B ≤ 1 ∧
      ∀ w ∉ B, (algorithm1 X.G X.W f 2 (toss w)).card ≤ exactCap N f d := by
  obtain ⟨B,hb,high⟩ := Law.high μ (X.predictable f (d := 2)) (by positivity) upper (L N)
  refine ⟨B ∪ X.exceptions f d,?_,?_⟩
  · have l : (2:ℝ)*((N:ℝ)+1)^7 ≤ 2^L N := by
      have z : 2*(N+1)^7 ≤ 2^L N := by
        apply le_trans _ (logbig N).le
        rw [show 8 = 7+1 by decide,pow_succ,mul_comm]
        exact Nat.mul_le_mul_left _ (by omega)
      exact_mod_cast z
    have h (S : Finset (Coins V 2)) (r : 2^L N * prob μ S ≤ 1) :
        2*((N:ℝ)+1)^7 * prob μ S ≤ 1 :=
      (mul_le_mul_of_nonneg_right l (sum_nonneg fun _ _ => wp ..)).trans r
    apply (mul_le_mul_of_nonneg_left (prob_add ..) (by positivity : (0:ℝ) ≤ ((N:ℝ)+1)^7)).trans
    linarith only [h B hb,h _ (X.probability f μ hf hd lower)]
  intro w good
  have bad := not_or.mp (mt mem_union.mpr good)
  obtain ⟨a,b⟩ := X.exact_bounds f w hf hn hd scale bad.2
  have x := high w bad.1 _ a
  have small : L N ≤ N*d*overhead N :=
    le_trans (by unfold overhead; omega : L N ≤ overhead N)
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos hn hd))
  apply (X.output_size f w).trans
  unfold exactCap
  nlinarith only [x,b,small]

end
end VFTEmulators.Live.Input
