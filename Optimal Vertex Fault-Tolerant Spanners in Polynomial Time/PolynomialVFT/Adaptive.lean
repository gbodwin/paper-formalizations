import PolynomialVFT.Basic
import PolynomialVFT.General
noncomputable section
namespace PolynomialVFT
open SimpleGraph Finset VFTSpanners
open scoped ENNReal
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V]

theorem reliable_tail {A : Type} [Fintype A] (P : A → Prop) (n : ℕ) :
    2^n * count (fun x : Fin (16*n) → A => ¬Reliable P (16*n ≤ 4*trials P x)) ≤
      Fintype.card (Fin (16*n) → A) := by
  by_cases h : Fintype.card A ≤ 2*count P
  · refine le_trans (Nat.mul_le_mul_left _ (count_mono ?_)) (lower_half P n h)
    intro x hx
    exact lt_of_not_ge fun he => hx ⟨fun _ => he,fun _ => by omega⟩
  by_cases hu : 8*count P ≤ Fintype.card A
  · refine le_trans (Nat.mul_le_mul_left _ (count_mono ?_)) (upper_eighth P n hu)
    intro x hx
    exact of_not_not fun hn => hx ⟨fun hh => (h hh).elim,fun hh => (hn hh).elim⟩
  simp [Reliable,h,le_of_not_ge hu]
  simp [count]

/-- Swap fresh randomness into one slot. No independence between the other
decisions is required. -/
theorem resample {B A : Type} [DecidableEq B] [Fintype B] [Fintype A] [Nonempty A]
    (e : B) (P : (B → A) → Prop) (b : ℕ)
    (h : ∀ x, b * count (fun a => P (Function.update x e a)) ≤ Fintype.card A) :
    b * count P ≤ Fintype.card (B → A) := by
  let sw : (B → A) × A ≃ (B → A) × A :=
    { toFun := fun z => (Function.update z.1 e z.2,z.1 e)
      invFun := fun z => (Function.update z.1 e z.2,z.1 e)
      left_inv := by intro z; simp [Function.update_idem,Function.update_eq_self]
      right_inv := by intro z; simp [Function.update_idem,Function.update_eq_self] }
  let g := fun z : (B → A) × A => if P z.1 then 1 else (0 : ℕ)
  have he : ∑ x : B → A, count (fun a => P (Function.update x e a)) =
      count P * Fintype.card A := by
    calc
      _ = ∑ z, g (sw z) := by
        rw [Fintype.sum_prod_type]
        simp only [g,sw,Equiv.coe_fn_mk,count,card_filter]
      _ = ∑ z, g z := sw.sum_comp _
      _ = _ := by
        rw [Fintype.sum_prod_type,count_def,card_filter,sum_mul]
        apply sum_congr rfl
        intro x _
        by_cases hx : P x <;> simp [g,hx]
  have hs := sum_le_sum (s := univ) fun x _ => h x
  rw [← mul_sum,he,sum_const,card_univ,smul_eq_mul,← mul_assoc] at hs
  exact Nat.le_of_mul_le_mul_right hs Fintype.card_pos

variable [Fintype V] {f n : ℕ} [NeZero f]

omit [Fintype V] in
theorem run_congr {T U : Test V} {l : List (Sym2 V)}
    (h : ∀ d ∈ l, ∀ E, T E d ↔ U E d) : run T l = run U l := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    rw [run,run,ih (fun _ he => h _ (List.mem_cons_of_mem _ he)),h d List.mem_cons_self]

omit [Fintype V] in
theorem independent {T U : Test V} {l : List (Sym2 V)} {e : Sym2 V}
    (hn : l.Nodup) (h : ∀ d, d ≠ e → ∀ E, T E d ↔ U E d) :
    before T e l = before U e l := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    obtain ⟨hd,hn⟩ := List.nodup_cons.mp hn
    rw [before,before,ih hn]
    split
    · subst d
      exact run_congr fun a ha => h a (fun he => hd (he ▸ ha))
    · rfl

theorem adaptive_edge (w : Sym2 V → ℝ) (t : ℕ) (l : List (Sym2 V)) (hn : l.Nodup)
    (e : Sym2 V) :
    2^n * count (fun r : Tape V f n =>
      ¬Reliable (event (f := f) w t (before (basic w t r) e l) e)
        (basic w t r (before (basic w t r) e l) e)) ≤ Fintype.card (Tape V f n) := by
  apply resample e
  intro r
  let E := before (basic w t r) e l
  refine le_trans (Nat.mul_le_mul_left _ (count_mono ?_))
    (reliable_tail (event (f := f) w t E e) n)
  intro x hx
  have he : before (basic w t (Function.update r e x)) e l = E := by
    apply independent hn
    intro d hd _
    simp [basic,Function.update_of_ne hd]
  rw [he] at hx
  simpa only [basic,Function.update_self] using hx

def WHP {A : Type} [Fintype A] (N : ℕ) (P : A → Prop) :=
  N * count (fun r => ¬ P r) ≤ Fintype.card A

omit [DecidableEq V] in
theorem edges (G : SimpleGraph V) : G.edgeFinset.card ≤ Fintype.card V ^ 2 := by
  apply G.card_edgeFinset_le_card_choose_two.trans
  rw [Nat.choose_two_right,pow_two]
  exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

theorem union_bound {A B : Type} [Fintype A] (D : Finset B) (P : B → A → Prop)
    (N L : ℕ) (hl : 0 < L) (hN : N*D.card ≤ L)
    (h : ∀ e ∈ D, L*count (P e) ≤ Fintype.card A) :
    N*count (fun a => ∃ e ∈ D, P e a) ≤ Fintype.card A := by
  have ht := sum_le_sum h
  rw [← mul_sum,sum_const,smul_eq_mul] at ht
  apply Nat.le_of_mul_le_mul_left _ hl
  nlinarith only [Nat.mul_le_mul_left N ht, Nat.mul_le_mul_right (Fintype.card A) hN,
    Nat.mul_le_mul_left (L*N) (count_some D P)]

theorem basic_whp (G : SimpleGraph V) (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e)
    (k : ℕ) (hk : 1 ≤ k) (hn : f ≤ Fintype.card V) (hN : Fintype.card V ^ 3 ≤ 2^n) :
    WHP (Fintype.card V) (fun r : Tape V f n =>
      Result G (output G w (basic w (2*k-1) r)) w k f (2*64*64^2)) := by
  let bad := fun e (r : Tape V f n) =>
    let T := basic w (2*k-1) r
    ¬Reliable (event (f := f) w (2*k-1) (before T e (greedyInput G w)) e)
      (T (before T e (greedyInput G w)) e)
  have hl : Fintype.card V * G.edgeFinset.card ≤ 2^n := by
    apply le_trans (Nat.mul_le_mul_left _ (edges G))
    rw [← pow_succ']
    exact hN
  have hnd := (greedyInput_perm G w).nodup_iff.mpr G.edgeFinset.nodup_toList
  refine le_trans (Nat.mul_le_mul_left _ (count_mono ?_))
    (union_bound G.edgeFinset bad _ _ (by positivity) hl
      (fun e _ => adaptive_edge w _ _ hnd e))
  intro r hr
  by_contra hh
  apply hr
  apply basic_bound G w hw k hk hn
  exact fun e he => of_not_not fun h => hh ⟨e,mem_edgeFinset.mpr he,h⟩

/-- Algorithm 1 with 48(1+floor(log₂ n)) fresh samples per input edge. -/
theorem theorem13 (G : SimpleGraph V) (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e)
    (k : ℕ) (hk : 1 ≤ k) (hn : f ≤ Fintype.card V) :
    WHP (Fintype.card V) (fun r : Tape V f (depth V * 3) =>
      Result G (output G w (basic w (2*k-1) r)) w k f (2*64*64^2)) := by
  apply basic_whp G w hw k hk hn
  rw [pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) _).le _

end PolynomialVFT
