import Sampler13
namespace LightEFTSpanners.NativeWeighted.Layers.Exact
open Finset Raw Raw.Binary CorrectedRuntime
open scoped NNReal
variable {n m N q b f : ℕ} {p : Ports n m N} {G : Graph (Fin n) (Fin m)}
variable {w : Fin m → ℝ≥0} {A H B : Ids m} {d : Rows n m} {T : Fin (q+1) → Ids m}

open Sampler FiniteProbability
variable {a s : ℕ} {r : ℚ} {t : ℝ≥0}
def Accurate (G : Graph (Fin n) (Fin m)) (w : Fin m → ℝ≥0) (t : ℝ≥0)
    (d : Rows n m) (r : ℚ) (b f a : ℕ) (T : Fin (q+1) → Ids m) :
    (l : List (Fin m)) → Tape m q a l.length → Prop :=
  List.rec (motive := fun l => Tape m q a l.length → Prop)
    (fun _ => True) (fun e l prev x =>
      let y := fun i => x i.succ
      prev y ∧ ¬bad G w t f T e (execute d r b f a T l y).toFinset (x 0))

theorem every_test (l : List (Fin m)) (ha : 0 < a) :
    (productLaw (batch m q a f)).prob (fun x =>
      ¬Accurate G w t d r b f a T l x) ≤
      (l.length:ℝ)*(((q+1:ℕ):ℝ)*(2*Real.exp (-(a:ℝ)/128))) := by
  induction l with
  | nil => simp [Accurate,Law.prob]
  | cons e l ih =>
    let ok := Accurate G w t d r b f a T
    have h := Sampler.fresh (batch m q a f) l.length (ok l) (ok (e::l))
      (fun x => bad G w t f T e (execute d r b f a T l x).toFinset)
      (((q+1:ℕ):ℝ)*(2*Real.exp (-(a:ℝ)/128))) (by
        intro x y hx hy
        simp only [ok,Accurate,Fin.cons_zero,Fin.cons_succ] at *
        exact ⟨hx,hy⟩)
      (fun _ => batch_bound _ ha)
    apply h.trans
    rw [List.length_cons,Nat.cast_add l.length 1,Nat.cast_one,add_mul (l.length:ℝ),one_mul]
    exact add_le_add ih le_rfl

theorem simultaneous (l : List (Fin m)) (hl : l.length ≤ m) (hq : q < m) :
    let N := Sampler.size n m
    let a := Sampler.reps N s
    let u := bits N m q a l.length f s
    let dec := unpack m q a l.length u f
    (random m q a l.length u).prob (fun x => dec.ok x ≠ true ∨
      ¬Accurate G w t d r b f a T l (dec.value x)) ≤ ((N:ℝ)^s)⁻¹ := by
  intro N a u dec
  have hN : 2 ≤ N := by unfold N Sampler.size;omega
  refine fair_bound (f:=f) (s:=s) hN (fun x => ¬Accurate G w t d r b f a T l x) ?_
  apply le_trans (every_test _ (reps_pos N s))
  apply le_trans _ (CorrectedVoting.exponential_union_bound N (s+1) a hN (reps_bound s N hN))
  have h₁ : l.length ≤ N := by unfold N Sampler.size;omega
  have h₂ : q+1 ≤ N := by unfold N Sampler.size;omega
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h₃ : l.length * (q+1) ≤ N^4 :=
    (Nat.mul_le_mul h₁ h₂).trans (by rw [← sq];exact Nat.pow_le_pow_right (by omega) (by decide))
  exact_mod_cast h₃

theorem simple_count (hn : 2 ≤ n) (hm : m ≤ n^2) (s : ℕ) :
    Sampler.reps (Sampler.size n m) s ≤ 3*Sampler.reps n s := by
  have hh : Sampler.size n m ≤ n^3 := by
    unfold Sampler.size
    nlinarith [Nat.mul_le_mul_right (n^2) hn]
  have hh' : digits (Sampler.size n m) ≤ 3*digits n := by
    apply (Nat.log2_lt (by unfold Sampler.size;omega)).mpr
    rw [mul_comm, pow_mul]
    exact hh.trans_lt (Nat.pow_lt_pow_left (Nat.lt_log2_self (n:=n)) (by decide))
  unfold Sampler.reps
  exact (Nat.mul_le_mul_left _ hh').trans_eq (by ring)

theorem one_fault (N s l q a m : ℕ) :
    let u := bits N m q a l 1 s
    rate 1 = 1/2 ∧ ∀ x : Fair.Word u, (Fair.toss (divisor 1) u).ok x = true ∧
      ((Fair.toss (divisor 1) u).value x = true ↔ x.val < 2^(u-1)) := by
  intro u
  refine ⟨by norm_num [rate,divisor],?_⟩
  have he : 2^u = 2*2^(u-1) := by
    unfold u bits
    rw [Fair.width_eq,Nat.add_sub_cancel,pow_succ,mul_comm]
  intro x
  have hx := x.isLt
  change x.val < 2^u at hx
  simp only [Fair.toss,show divisor 1 = 2 from rfl,decide_eq_true_eq]
  omega

end LightEFTSpanners.NativeWeighted.Layers.Exact
