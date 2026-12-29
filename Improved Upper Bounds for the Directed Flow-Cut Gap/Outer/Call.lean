import Outer.Solver
namespace Directed.Outer
open Weighted Finset Ram
variable {I J Z : Type} [Fintype I] [Fintype J] [Fintype Z] [DecidableEq I] [DecidableEq J] [DecidableEq Z]

abbrev Response (I : Type) := Paid (Option ((I → ℚ) × Batch (Finset I)))
def call (s : LP I J Z) (M : Index I J Z → Row I J Z) (c : I → ℚ)
    (round : (I → ℚ) → Batch (Finset I)) (h : ℕ) : Response I :=
  let p := s (dense M) (cost c)
  (p.1.map (fun x => (sol x, round (sol x))),
    dimensionsFee (Fintype.card (Index I J Z)) (Fintype.card (Column I J Z)) h + p.2)

def setup (h B a d : ℕ) := prepareFee h + service a d (input h B)
def full (h B a d C fee : ℕ) := setup h B a d + total h C fee

def Guarantee (n C h B a d fee : ℕ) (R : Finset (Finset I)) (c : I → ℚ) (out : Response I) :=
  out.2 ≤ setup h B a d ∧
  match out.1 with
  | none => ∅ ∈ R
  | some (w,batch) =>
    (∃ f : ↥R → ℚ, Optimal c w f) ∧
    (∀ r s : ℚ, 1 ≤ r → (n:ℚ) ≤ r^3 → 0 ≤ s → ∑ i, w i ≤ s^2 →
      Good C n (Weighted.bound n) batch.plan (Hits R) (Ratio R n c r s)) ∧
    batch.plan.bits C ≤ Serial.tapeBound h C ∧
    ∀ t, t.length = batch.plan.bits C → out.2+(batch.execute t).2 ≤ full h B a d C fee

theorem run {M : Index I J Z → Row I J Z} {c : I → ℚ}
    {R : Finset (Finset I)} {s : LP I J Z} {n C h B a d fee : ℕ}
    (round : (I → ℚ) → Batch (Finset I)) (orig : (I → ℚ) → Plan (Finset I))
    (alg : ExactLP s a d) (ex : Exact M R ℚ) (hc : ∀ i, 0 ≤ c i)
    (u : Fintype.card I ≤ h) (v : Fintype.card J ≤ h*h) (z : Fintype.card Z ≤ h)
    (lo : Weighted.bound n ≤ h) (size : objectiveSize c + 2 ≤ B)
    (meter : ∀ w, (∀ i, 0 ≤ w i) → Refines (round w) (orig w) fee)
    (correct : Contract (adapt s) M c → Approximates n C R c
      (((adapt s) M c).map (fun w => (w,orig w)))) :
    Guarantee n C h B a d fee R c (call s M c round h) := by
  obtain ⟨ok,paid⟩ := contract alg ex hc size
  obtain ⟨sz,feeOK⟩ := dims u v z B
  have p : (call s M c round h).2 ≤ setup h B a d := by
    exact Nat.add_le_add feeOK (paid.trans (by unfold service; gcongr))
  refine ⟨p,?_⟩
  have f := correct ok
  unfold adapt at f
  unfold call at *
  dsimp only at *
  cases e : (s (dense M) (cost c)).1 with
  | none =>
    rw [e] at f
    exact f
  | some x =>
    rw [e] at f
    let w := sol x
    obtain ⟨⟨y,hy⟩,good⟩ := f
    have m := meter w hy.2.1
    have a1 : (n:ℚ) ≤ (n+1:ℚ)^3 := by
      exact le_trans (by linarith : (n:ℚ) ≤ n+1) (le_self_pow₀ (by simp) (by decide))
    have a2 : 0 ≤ ∑ i, w i := sum_nonneg fun i _ => hy.2.1 i
    have a3 : ∑ i, w i ≤ (∑ i, w i + 1)^2 := by nlinarith [sq_nonneg (∑ i, w i)]
    obtain ⟨_,tape,_,exec⟩ := finish m (good _ _ (by simp) a1 (by linarith) a3) lo
    refine ⟨⟨y,hy⟩,fun r t hr hi ht hw => (finish m (good r t hr hi ht hw) lo).1,tape,?_⟩
    intro t l
    exact Nat.add_le_add p (exec t l)
end Directed.Outer
