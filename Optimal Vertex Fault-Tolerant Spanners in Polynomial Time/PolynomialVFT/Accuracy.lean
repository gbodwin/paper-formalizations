import PolynomialVFT.Adaptive
noncomputable section
namespace PolynomialVFT
open SimpleGraph Finset VFTSpanners
open scoped ENNReal
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V]

variable {A : Type} [Fintype A] {n : ℕ}

theorem finite_gap (i : Fin 16) :
    2 * (256+i.val)^256 ≤ (16^16 * (17^(i.val+1)*16^(15-i.val)))^16 := by
  revert i
  decide +kernel

def score (P : A → Prop) (x : Fin n → A) :=
  ∏ j, if P (x j) then 17 else (16 : ℕ)

omit [Fintype A] in
theorem score_eq (P : A → Prop) (x : Fin n → A) :
    score P x = 17^trials P x * 16^trials (fun z => ¬ P z) x := by
  unfold score
  rw [prod_ite]
  simp [trials,count_def]

theorem score_sum (P : A → Prop) (n : ℕ) :
    (∑ x : Fin n → A, score P x) = (16 * Fintype.card A + count P)^n := by
  let g := fun (_ : Fin n) (x : A) => 16 + (if P x then 1 else 0 : ℕ)
  have hi (x : Fin n → A) : score P x = ∏ i, g i (x i) := by
    apply prod_congr rfl
    intro i _
    unfold g
    split <;> rfl
  simp_rw [hi]
  rw [← Fintype.prod_sum g]
  simp [g,sum_add_distrib,count,Nat.mul_comm]

omit [Fintype A] in
theorem score_mono (P : A → Prop) (x : Fin n → A) (m d : ℕ) (hd : n = m+d)
    (hm : m ≤ trials P x) : 17^m * 16^d ≤ score P x := by
  let a := trials P x - m
  let b := trials (fun z => ¬ P z) x
  have he : d = a+b := by
    have ht := trials_flip P x
    unfold a b
    omega
  have he' : trials P x = m+a := by unfold a; omega
  rw [score_eq,he,he',pow_add,pow_add]
  have hh := Nat.pow_le_pow_left (by decide : 16 ≤ 17) a
  change _ ≤ _ * 16^b
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hh)

def positiveError (P : A → Prop) (x : Fin n → A) :=
  n*Fintype.card A + 8*n*count P < 8*trials P x * Fintype.card A

theorem upper_deviation [Nonempty A] (P : A → Prop) (b : ℕ) :
    2^b * count (positiveError (n := 16*(16*b)) P) ≤ Fintype.card (Fin (16*(16*b)) → A) := by
  let N := Fintype.card A
  let M := count P
  let t := 16*(16*b)
  have hn : 0 < N := Fintype.card_pos
  by_cases h : 15*N < 16*M
  · have hz : count (positiveError (n := 16*(16*b)) P) = 0 := by
      rw [count_def,card_eq_zero,eq_empty_iff_forall_notMem]
      intro x hx
      have hh : t*N+8*t*M < 8*trials P x*N := (mem_filter.mp hx).2
      have hu : trials P x ≤ t := by have ht := trials_flip P x; unfold t; omega
      nlinarith only [hh,Nat.mul_le_mul_left t h.le,Nat.mul_le_mul_right N hu]
    simp [hz]
  let i : Fin 16 := ⟨(16*M+N-1)/N, (Nat.div_lt_iff_lt_mul hn).mpr (by omega)⟩
  have hlo : i.val*N ≤ 16*M+N := (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
  have hhi : 16*M ≤ i.val*N := by
    have hh := Nat.lt_mul_div_succ (16*M+N-1) hn
    rw [mul_add,mul_one,mul_comm N] at hh
    change 16*M ≤ ((16*M+N-1)/N)*N
    omega
  let W := 17^(i.val+1)*16^(15-i.val)
  have hh : W^(16*b)*count (positiveError (n := t) P) ≤ (16*N+M)^t := by
    rw [← score_sum P t,count_def,card_filter,mul_sum]
    apply sum_le_sum
    intro x _
    split
    · rename_i hx
      have h1 : t*N+8*t*M < 8*trials P x*N := hx
      have h2 : (i.val+1)*(16*b) ≤ trials P x := by
        apply Nat.le_of_mul_le_mul_right _ hn
        unfold t at h1
        nlinarith only [h1,Nat.mul_le_mul_right b hlo]
      unfold W
      rw [mul_pow,← pow_mul,← pow_mul,mul_one]
      apply score_mono P x _ _ _ h2
      unfold t
      rw [← add_mul,show i.val+1+(15-i.val) = 16 by omega]
    · simp
  have hgap : 2^b * (256+i.val)^t ≤ 16^t * W^(16*b) := by
    have h0 := Nat.pow_le_pow_left (finite_gap i) b
    rw [mul_pow,← pow_mul,← pow_mul,mul_pow,← pow_mul] at h0
    rw [show 256*b = t by unfold t; ring] at h0
    exact h0
  have hweight : (16:ℕ)^t*(16*N+M)^t ≤ (256+i.val)^t*N^t := by
    rw [← mul_pow,← mul_pow]
    exact Nat.pow_le_pow_left (by nlinarith) _
  rw [Fintype.card_fun,Fintype.card_fin]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 16^t * W^(16*b) by unfold W; positivity)
  change 16^t * W^(16*b) * (2^b * count (positiveError (n := t) P)) ≤ 16^t * W^(16*b) * N^t
  calc
    _ = 2^b * (16^t * (W^(16*b)*count (positiveError (n := t) P))) := by ring
    _ ≤ 2^b * ((256+i.val)^t*N^t) :=
      Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ hh).trans hweight)
    _ = (2^b * (256+i.val)^t)*N^t := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hgap

/-- Two cross-multiplied inequalities giving absolute error at most 1/8. -/
def Eighth (P : A → Prop) (x : Fin n → A) :=
  8*trials P x * Fintype.card A ≤ n*Fintype.card A + 8*n*count P ∧
  8*n*count P ≤ n*Fintype.card A + 8*trials P x * Fintype.card A

theorem two_sided [Nonempty A] (P : A → Prop) (b : ℕ) :
    2^b * count (fun x : Fin (16*(16*(b+1))) → A => ¬Eighth P x) ≤
      Fintype.card (Fin (16*(16*(b+1))) → A) := by
  let n := 16*(16*(b+1))
  let Q := fun z => ¬P z
  have h : count (fun x : Fin n → A => ¬Eighth P x) ≤
      count (positiveError (n := n) P) + count (positiveError (n := n) Q) := by
    apply le_trans _ (count_or _ _)
    apply count_mono
    intro x hx
    by_contra he
    have ht : trials P x + trials Q x = n := trials_flip _ _
    have hp : count P + count Q = Fintype.card A := count_not P
    apply hx
    unfold positiveError at he
    rw [not_or] at he
    refine ⟨not_lt.mp he.1,?_⟩
    nlinarith only [not_lt.mp he.2,
      congrArg (fun z => z * Fintype.card A) ht,congrArg (fun z => n*z) hp]
  apply le_trans (Nat.mul_le_mul_left _ h)
  have hu := upper_deviation P (b+1)
  have hl := upper_deviation Q (b+1)
  rw [pow_succ] at hu hl
  unfold n
  nlinarith only [hu,hl]

variable [Fintype V] {f : ℕ} [NeZero f]

theorem adaptive_accuracy (w : Sym2 V → ℝ) (t : ℕ) (l : List (Sym2 V))
    (hn : l.Nodup) (e : Sym2 V) (b : ℕ) :
    2^b * count (fun r : Tape V f (16*(b+1)) =>
      ¬Eighth (event w t (before (basic w t r) e l) e) (r e)) ≤
        Fintype.card (Tape V f (16*(b+1))) := by
  apply resample e
  intro r
  let E := before (basic w t r) e l
  refine le_trans (Nat.mul_le_mul_left _ (count_mono ?_))
    (two_sided (event (f := f) w t E e) b)
  intro x hx
  have he : before (basic w t (Function.update r e x)) e l = E := by
    apply independent hn
    intro d hd _
    simp [basic,Function.update_of_ne hd]
  rw [he,Function.update_self] at hx
  exact hx

/-- Lemma 3.1 for 256(3(1+floor(log₂ n))+1) fresh draws per edge. -/
theorem lemma31 (G : SimpleGraph V) (w : Sym2 V → ℝ) (t f : ℕ) [NeZero f] :
    WHP (Fintype.card V) (fun r : Tape V f (16*(depth V*3+1)) =>
      ∀ e ∈ G.edgeSet, Eighth (event w t (before (basic w t r) e (greedyInput G w)) e) (r e)) := by
  let bad := fun e (r : Tape V f (16*(depth V*3+1))) =>
    ¬Eighth (event w t (before (basic w t r) e (greedyInput G w)) e) (r e)
  have hl : Fintype.card V * G.edgeFinset.card ≤ 2^(depth V*3) := by
    apply le_trans (Nat.mul_le_mul_left _ (edges G))
    rw [← pow_succ',pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) _).le _
  have hnd := (greedyInput_perm G w).nodup_iff.mpr G.edgeFinset.nodup_toList
  refine le_trans (Nat.mul_le_mul_left _ (count_mono ?_))
    (union_bound G.edgeFinset bad _ _ (by positivity) hl
      (fun e _ => adaptive_accuracy w _ _ hnd e _))
  intro r hr
  by_contra hh
  exact hr fun e he => of_not_not fun h => hh ⟨e,mem_edgeFinset.mpr he,h⟩

end PolynomialVFT
