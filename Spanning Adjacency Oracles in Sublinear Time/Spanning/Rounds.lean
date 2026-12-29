import Spanning.Cascade

namespace Spanning.State
open Finset
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]
  {V : Type} [DecidableEq V] [Fintype V] {G H : Graph V} {ε : K} {L k : ℕ}

def rest (G : Graph V) (pre : List (RunState V)) :=
  G \ answers G (pre.map RunState.cur)

omit [Fintype V] in
theorem rest_cons (G : Graph V) (z : RunState V) (pre : List (RunState V)) :
    rest G (z::pre) = rest (G \ output G z.cur) pre := by
  unfold rest
  rw [List.map_cons,or_step]
  ext e
  simp only [mem_sdiff,mem_union]
  tauto

theorem Excellent.at_round {M : ℕ} {zs : List (RunState V)}
    (a : Excellent L M G k zs) (pre : List (RunState V)) (z : RunState V)
    (post : List (RunState V)) (eq : zs = pre ++ z::post) :
    meets (rest G pre) L M z := by
  induction a generalizing pre with
  | nil H => simp at eq
  | cons _ ok _ ih =>
    cases pre with
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at eq
      obtain ⟨rfl,_⟩ := eq
      simpa [rest,answers] using ok
    | cons x xs =>
      simp only [List.cons_append,List.cons.injEq] at eq
      obtain ⟨rfl,tail⟩ := eq
      rw [rest_cons]
      exact ih xs tail

def successK (G : Graph V) (ε : K) (L k : ℕ) (zs : List (RunState V)) :=
  zs.length = k ∧ Certificate G (answers G (zs.map RunState.cur)) k ∧
  ((answers G (zs.map RunState.cur)).card : K) ≤ k*((1+ε)*Fintype.card V) ∧
  ∀ pre z post, zs = pre ++ z::post → success (rest G pre) ε L z

theorem Excellent.quality {zs : List (RunState V)} (ep : 0 < ε) (lp : 0 < L)
    (a : Excellent L (allowance ε (Fintype.card V) L) G k zs) : successK G ε L k zs := by
  let n := Fintype.card V
  have h : ((n-1 + L*allowance ε n L : ℕ) : K) ≤ (1+ε)*n := by
    rw [Nat.cast_add,add_mul,one_mul]
    exact add_le_add (Nat.cast_le.mpr (Nat.sub_le n 1)) (total_extra ep lp n)
  obtain ⟨_,len,cert,size⟩ := a.or_certificate
  refine ⟨len,cert,?_,?_⟩
  · apply le_trans (Nat.cast_le.mpr size)
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
  · intro pre z post eq
    obtain ⟨endp,exits,span,bound⟩ := a.at_round pre z post eq
    exact ⟨endp,fun b hb => le_trans (Nat.cast_le.mpr (exits b hb).2) (allowance_le ep n L),
      span,le_trans (Nat.cast_le.mpr bound) h⟩

open Classical in
/-- Explicit probability bound for all k rounds, all exits, the certificate
and the output sizes. The experiment draws from the original graph. -/
theorem ideal_k (G : Graph V) (k : ℕ) (hn : 2 ≤ Fintype.card V)
    (ep : 0 < ε) (es : ε < 1) :
    let n := Fintype.card V
    let L := Nat.clog 2 n
    Dice.prob (fun zs => ¬successK G ε L k zs)
      (experiment G L (factor ε L) (L*99) k) * ((n^97 : ℕ) : ℚ) ≤ k := by
  intro n L
  have large : n ≤ 2^L := Nat.le_pow_clog (by decide) _
  have lp : 0 < L := Nat.clog_pos (by decide) hn
  have hl : L ≤ n := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    (Nat.lt_two_pow_self).le
  have p := rounded ep es lp (V := V) large
  let P := fun zs => ¬successK G ε L k zs
  let D := experiment G L (factor ε L) (L*99) k
  have bound : Dice.prob P D * ((2^(L*99) : ℕ) : ℚ) ≤ ((k*(n+L) : ℕ) : ℚ) := by
    apply cascade_bound p (L*99) (show Residual G G 0 from ⟨Subset.rfl,by simp⟩)
    intro zs ok
    simp [Dice.prob,P,ok.quality ep lp]
  have a : (0 : ℚ) < ((n+L : ℕ) : ℚ) := by exact_mod_cast (show 0 < n+L by omega)
  have b : ((n+L : ℕ) : ℚ) * ((n^97 : ℕ) : ℚ) ≤ ((2^(L*99) : ℕ) : ℚ) := by
    exact_mod_cast dyadic_budget hn hl large
  apply le_of_mul_le_mul_right _ a
  rw [mul_assoc,mul_comm _ ((n+L : ℕ) : ℚ),← Nat.cast_mul k (n+L)]
  exact (mul_le_mul_of_nonneg_left b (Dice.prob_unit P D).1).trans bound

omit [FloorSemiring K] in
theorem increase {η : K} (le : ε ≤ η) {zs : List (RunState V)}
    (ok : successK G ε L k zs) : successK G η L k zs := by
  have nn : (0 : K) ≤ Fintype.card V := Nat.cast_nonneg _
  have base := mul_le_mul_of_nonneg_right (add_le_add_right le (1:K)) nn
  refine ⟨ok.1,ok.2.1,ok.2.2.1.trans (mul_le_mul_of_nonneg_left base (Nat.cast_nonneg _)),?_⟩
  intro pre z post eq
  obtain ⟨a,b,c,d⟩ := ok.2.2.2 pre z post eq
  exact ⟨a,fun i hi => (b i hi).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right le nn) (Nat.cast_nonneg _)),c,d.trans base⟩

open Classical in
/-- Clamp ε for the correctness claim only. No uniform runtime for unbounded ε
is inferred from this choice. -/
theorem lemma_2_9_capped (G : Graph V) (k : ℕ) (hn : 2 ≤ Fintype.card V)
    (ep : 0 < ε) :
    let n := Fintype.card V
    let L := Nat.clog 2 n
    let η := min ε (1/2)
    Dice.prob (fun zs => ¬successK G ε L k zs)
      (experiment G L (factor η L) (L*99) k) * ((n^97 : ℕ) : ℚ) ≤ k := by
  intro n L η
  have pos : 0 < η := lt_min ep (by norm_num)
  have small : η < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  apply le_trans _ (ideal_k G k hn pos small)
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  change Dice.prob (fun zs => ¬successK G ε L k zs) (experiment G L (factor η L) (L*99) k) ≤
    Dice.prob (fun zs => ¬successK G η L k zs) (experiment G L (factor η L) (L*99) k)
  generalize experiment G L (factor η L) (L*99) k = D
  induction D with
  | done zs =>
    by_cases ok : successK G η L k zs
    · simp [Dice.prob,ok,increase (show η ≤ ε from min_le_left _ _) ok]
    · simpa [Dice.prob,ok] using (Dice.prob_unit (fun w => ¬successK G ε L k w)
        (.done zs)).2
  | roll E live next ih =>
    rw [Dice.prob,Dice.prob]
    exact div_le_div_of_nonneg_right (sum_le_sum (fun i _ => ih i)) (Nat.cast_nonneg _)

end Spanning.State
