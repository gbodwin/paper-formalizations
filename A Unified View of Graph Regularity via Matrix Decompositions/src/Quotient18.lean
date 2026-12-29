import Answer18
noncomputable section
open scoped Classical RealInnerProductSpace
open Finset
namespace GraphRegularity.Compress
open Learn Oracle
variable {V L : Type} [Fintype V] [Fintype L]

def push (A : Mat V) (f : V → L) : Mat L := fun b => ∑ p ∈ cell f b, A p

theorem push_rect (A : Mat V) (f : V → L) (C : Cut L) :
    rect (push A f) C = rect A (C.1 ∘ f,C.2 ∘ f) := by
  rw [rect,rect,← sum_fiberwise univ (block f) (fun p => if inside (C.1 ∘ f,C.2 ∘ f) p then A p else 0)]
  apply sum_congr rfl
  intro b _
  rw [push,ite_sum_zero]
  apply sum_congr rfl
  intro p hp
  have e := (mem_filter.mp hp).2
  change (f p.1,f p.2) = b at e
  subst b
  rfl

theorem push_close {A Y : Mat V} {δ : ℝ} (h : ∀ C, |rect (A-Y) C| ≤ δ) (f : V → L) (C : Cut L) :
    |rect (push A f - push Y f) C| ≤ δ := by
  rw [rect_sub,push_rect,push_rect,← rect_sub]
  exact h _

abbrev Grid (L : Type) [Fintype L] := L → Fin (Fintype.card L + 1)
def guess (q : Grid L) (b : L) : ℝ := ((q b).val + (1:ℝ)) / Fintype.card L

theorem guess_pos [Nonempty L] (q : Grid L) (b : L) : 0 < guess q b := by
  have h : 0 < (Fintype.card L:ℝ) := by exact_mod_cast Fintype.card_pos (α := L)
  unfold guess
  positivity

theorem grid [Nonempty L] (p : L → ℝ) (hp : Prob p) :
    ∃ q : Grid L, mass (guess q) ≤ 3 ∧ ∀ b, p b ≤ guess q b := by
  let n := Fintype.card L
  have hn : 0 < (n:ℝ) := by exact_mod_cast (Fintype.card_pos (α := L))
  have le (b : L) : p b ≤ 1 := (single_le_sum (fun i _ => hp.1 i) (mem_univ b)).trans_eq hp.2
  let q : Grid L := fun b => ⟨⌈n * p b⌉₊,Nat.lt_succ_iff.mpr
    (Nat.ceil_le.mpr (by simpa using mul_le_mul_of_nonneg_left (le b) hn.le))⟩
  refine ⟨q,?_,fun b => ?_⟩
  · apply le_trans (b := ∑ b, (p b + 2/n))
    · apply sum_le_sum
      intro b _
      change ((⌈(n:ℝ)*p b⌉₊:ℝ)+1)/n ≤ _
      have k := Nat.ceil_lt_add_one (mul_nonneg hn.le (hp.1 b))
      field_simp
      linarith
    · rw [sum_add_distrib,show ∑ b, p b = 1 from hp.2,sum_const,card_univ,nsmul_eq_mul]
      change 1 + n * (2/(n:ℝ)) ≤ 3
      rw [mul_div_cancel₀ _ hn.ne']
      norm_num
  · change _ ≤ ((⌈(n:ℝ)*p b⌉₊:ℝ)+1)/n
    rw [le_div_iff₀ hn]
    linarith only [Nat.le_ceil ((n:ℝ)*p b)]

theorem dominated [Nonempty V] [Nonempty L] {d : V → ℝ} (hd : ∀ i, 0 < d i) (f : V → L) :
    ∃ q : Grid L, mass (guess q) ≤ 3 ∧
    ∀ b, weight d f b ≤ mass d ^ 2 * (guess q b.1 * guess q b.2) := by
  let w := side d f (fun _ => true)
  have e : mass w = mass d := by
    unfold mass w side
    rw [sum_comm]
    simp
  have hn (b) : 0 ≤ w b := by
    apply sum_nonneg
    intro i _
    split <;> simp [(hd i).le]
  obtain ⟨q,hq,bound⟩ := grid _ (norm_prob hn (e.symm ▸ positive_mass hd))
  have up (b) : w b ≤ guess q b * mass d := by
    have k := bound b
    rw [normed,e] at k
    exact (div_le_iff₀ (positive_mass hd)).mp k
  refine ⟨q,hq,fun b => ?_⟩
  rw [weight_factor f hd]
  exact (mul_le_mul (up b.1) (up b.2) (hn _) ((hn _).trans (up _))).trans_eq (by ring)

theorem compress_norm {d : V → ℝ} (f : V → L) {u : L → ℝ} (hu : ∀ j, 0 < u j)
    (bound : ∀ b, weight d f b ≤ mass d ^ 2 * (u b.1 * u b.2))
    (Y : Vec (V × V)) :
    ‖input (push (raw d Y) f) u‖^2 ≤ (mass d * ‖Y‖)^2 := by
  rw [frobenius _ hu,mul_pow,EuclideanSpace.real_norm_sq_eq,← sum_fiberwise univ (block f),mul_sum]
  apply sum_le_sum
  intro b _
  rw [div_le_iff₀ (mul_pos (hu _) (hu _))]
  have h := sum_mul_sq_le_sq_mul_sq (cell f b) (fun p => Y p) (root d)
  apply h.trans
  apply (mul_le_mul_of_nonneg_left (bound b) (sum_nonneg fun p _ => sq_nonneg (Y p))).trans_eq
  change _ = mass d ^ 2 * (∑ p ∈ cell f b, Y p ^2) * (u b.1 * u b.2)
  ring

theorem proxy [Nonempty V] [Nonempty L] {A : Mat V} (f : V → L)
    {s : ℕ} {B δ : ℝ} (hs : 0 < s) (promise : ∃ d, Pseudo A d s B)
    (he : B ≤ Real.sqrt s * δ) :
    ∃ (q : Grid L) (Y : Mat L), (∀ r, Pseudo Y (guess q) r (3*B)) ∧
      ∀ C, |rect (push A f - Y) C| ≤ δ := by
  obtain ⟨d,h⟩ := promise
  obtain ⟨i,hi,hi'⟩ := lemma10 A hs h
  let W := approx (input A d) (atom d) i
  have hn : mass d * ‖W‖ ≤ B := (pseudo_mono A h hi.le).2
  obtain ⟨q,hq,bound⟩ := dominated h.1 f
  refine ⟨q,push (raw d W) f,fun r => ?_,push_close (fun C => ?_) f⟩
  · apply pseudo_of_frobenius _ (guess_pos q)
    have le := le_of_sq_le_sq (compress_norm f (guess_pos q) bound W)
      (mul_nonneg (mass_nn h.1) (norm_nonneg _))
    exact mul_le_mul hq (le.trans hn) (norm_nonneg _) (by norm_num)
  · rw [restore h.1]
    have k := (hi' C).trans he
    rw [mul_comm (Real.sqrt s)] at k
    exact le_of_mul_le_mul_right k (by positivity)

end GraphRegularity.Compress
