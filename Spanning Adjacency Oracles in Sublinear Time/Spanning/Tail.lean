import Spanning.Bucket
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-! Exact finite counting, avoiding real-valued approximations. At most a
1/q fraction means q times the count of bad tapes is at most the total. -/
namespace Spanning
open Finset

theorem bernoulli_nat (f s d : ℕ) : f^d * (f + d*s) ≤ (f+s)^d * f := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc
      _ ≤ f^d * (f+d*s) * (f+s) := by
        have h : f^(d+1)*(f+(d+1)*s) + f^d*d*s*s = f^d*(f+d*s)*(f+s) := by ring
        exact h ▸ Nat.le_add_right _ _
      _ ≤ (f+s)^d * f * (f+s) := Nat.mul_le_mul_right _ ih
      _ = _ := by ring

theorem amplify_misses {f s d : ℕ} (pos : 0 < d) (bound : f ≤ d*s) (j : ℕ) :
    2^j * f^(d*j) ≤ (f+s)^(d*j) := by
  rw [pow_mul,pow_mul,← mul_pow]
  apply Nat.pow_le_pow_left
  by_cases hz : f = 0
  · simp [hz,zero_pow (Nat.ne_of_gt pos)]
  have a := bernoulli_nat f s d
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hz)
  calc
    _ = f^d * (f+f) := by ring
    _ ≤ f^d * (f+d*s) := Nat.mul_le_mul_left _ (Nat.add_le_add_left bound _)
    _ ≤ _ := a

variable {A : Type} [DecidableEq A]
def tapes (E : Finset A) (m : ℕ) : Finset (Fin m → A) :=
  Fintype.piFinset fun _ => E

omit [DecidableEq A] in
@[simp] theorem tapes_card (E : Finset A) (m : ℕ) : (tapes E m).card = E.card^m :=
  Fintype.card_piFinset_const E m

def misses (E S : Finset A) (m : ℕ) : Finset (Fin m → A) :=
  (tapes E m).filter fun w => ∀ i, w i ∉ S

theorem count_misses (E S : Finset A) (m : ℕ) :
    (misses E S m).card = (E \ S).card^m := by
  have eq : misses E S m = tapes (E \ S) m := by
    ext w
    simp only [misses,tapes,mem_filter,Fintype.mem_piFinset,mem_sdiff]
    exact ⟨fun h i => ⟨h.1 i,h.2 i⟩,fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩⟩
  rw [eq,tapes_card]

/-- Conditional on the state at a fresh attempt, under independent, uniform
draws with replacement, this is the exact finite-space tail for Lemma 2.3. -/
theorem uniform_miss_bound {E S : Finset A} (sub : S ⊆ E) {d : ℕ} (pos : 0 < d)
    (bound : (E \ S).card ≤ d*S.card) (j : ℕ) :
    2^j * (misses E S (d*j)).card ≤ (tapes E (d*j)).card := by
  rw [count_misses,tapes_card]
  have b := amplify_misses pos bound j
  rwa [card_sdiff_add_card_eq_card sub] at b

/-- Union over bad events, with no independence assumption on these events. -/
theorem finite_union {ι : Type} (I : Finset ι) (events : ι → Finset A)
    {q N : ℕ} (bounds : ∀ i ∈ I, q * (events i).card ≤ N) :
    q * (I.biUnion events).card ≤ I.card * N := by
  apply le_trans (Nat.mul_le_mul_left q card_biUnion_le)
  rw [Finset.mul_sum]
  simpa using Finset.sum_le_sum bounds

end Spanning
