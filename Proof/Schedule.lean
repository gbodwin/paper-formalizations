import Adaptive
import Outcome
import FairIDs
namespace LightEFTSpanners.NativeWeighted.Layers.Sampler
open Finset LightSpanners.FiniteSampling FiniteProbability
open scoped NNReal
variable {n m q b f a : ℕ}
variable {G : Graph (Fin n) (Fin m)} {w : Fin m → ℝ≥0} {t : ℝ≥0}
variable {A H : Ids m} {T : Fin (q+1) → Ids m} {es R : List (Fin m)} {e : Fin m}
attribute [local instance] Classical.propDecidable
variable {d : Rows n m} {r : ℚ}
open Raw Raw.Binary CorrectedRuntime

def size (n m : ℕ) := n+m+2
def reps (N s : ℕ) := 128*(s+1+5)*digits N

theorem reps_pos (N s : ℕ) : 0 < reps N s := by unfold reps digits;positivity

theorem reps_bound (s N : ℕ) (hn : 2 ≤ N) :
    128*((s+1+5:ℕ):ℝ)*Real.log N ≤ reps N s := by
  have h : (N:ℝ) ≤ (2:ℝ)^digits N := by exact_mod_cast (Nat.lt_log2_self (n:=N)).le
  have hn' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog := Real.log_le_log hn' h
  rw [Real.log_pow] at hlog
  have h₂ : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hl := hlog.trans (mul_le_of_le_one_right (by positivity) h₂)
  unfold reps
  push_cast
  gcongr

def Good (G : Graph (Fin n) (Fin m)) (w : Fin m → ℝ≥0) (A : Ids m) (q f : ℕ)
    (t : ℝ≥0) (o : Option (Ids m)) := ∃ Y, o = some Y ∧ Result G w A q f t Y

def simulate (d : Rows n m) (r : ℚ) (b f s : ℕ) (T : Fin (q+1) → Ids m)
    (H : Ids m) (l : List (Fin m)) :=
  let N := size n m
  let a := reps N s
  let u := bits N m q a l.length f s
  let dec := unpack m q a l.length u f
  fun x : Bits m q a l.length u =>
    if dec.ok x then some (H ∪ (execute d r b f a T l (dec.value x)).toFinset) else none

noncomputable def law (d : Rows n m) (r : ℚ) (b f s : ℕ) (T : Fin (q+1) → Ids m)
    (H : Ids m) (l : List (Fin m)) : Law (Option (Ids m)) :=
  (random _ _ _ _ _).map (simulate d r b f s T H l)

set_option maxHeartbeats 1200000 in
theorem confidence (hd : Represents d G w A b) (hr : Fits b r) (ht : (r:ℝ) = (t:ℝ))
    (hb : Cover G A H q T) (hf : 2*f ≤ q) (h : q < m) (ht' : 1 < t)
    (ho : Order w A es) (hl : es.length ≤ m)
    (hw : (totalWeight w H:ℝ) ≤ 6*(minimumPreserverWeight G w A q:ℝ)) (s : ℕ) :
    (law d r b f s T H (remaining es H)).prob
      (fun o => ¬ Good G w A q f t o) ≤ ((size n m:ℝ)^s)⁻¹ := by
  let l := remaining es H
  let N := size n m
  let a := reps N s
  let u := bits N m q a l.length f s
  let dec := unpack m q a l.length u f
  let P := fun x : Tape m q a l.length => ¬ History G w t f H T l (execute d r b f a T l x)
  have hN : 2 ≤ N := by unfold N size;omega
  have hs : ∀ j ∈ l, j ∈ A ∧ j ∉ H := by
    intro j hj
    obtain ⟨he,hne⟩ := List.mem_filter.mp hj
    exact ⟨(ho.mem _).mp he,of_decide_eq_true hne⟩
  have hprob : (productLaw (batch m q a f)).prob P ≤ ((N:ℝ)^(s+1))⁻¹ := by
    apply le_trans (adaptive hd hr ht hb hf (reps_pos N s) ht'.le hs)
    apply le_trans _ (CorrectedVoting.exponential_union_bound N (s+1) a hN (reps_bound s N hN))
    have h₁ : l.length ≤ N := (List.length_filter_le _ _).trans
      (hl.trans (by unfold N size;omega))
    have h₂ : q+1 ≤ N := by unfold N size;omega
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have h₃ : l.length * (q+1) ≤ N^4 :=
      (Nat.mul_le_mul h₁ h₂).trans (by rw [← sq];exact Nat.pow_le_pow_right (by omega) (by decide))
    exact_mod_cast h₃
  unfold law
  rw [Law.prob_map]
  apply le_trans _ (fair_bound hN P hprob)
  apply Law.prob_mono
  intro x hx
  by_cases hdec : dec.ok x = true
  · right
    intro hist
    apply hx
    refine ⟨_,?_,result hb ho ht' hf hw hist⟩
    exact ite_eq_left hdec
  · exact Or.inl hdec

end LightEFTSpanners.NativeWeighted.Layers.Sampler
