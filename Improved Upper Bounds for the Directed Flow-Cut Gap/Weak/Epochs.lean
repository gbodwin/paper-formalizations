import Directed.TieEpoch
namespace Directed.Direct
open Finset Adaptive Maker
variable {V : Type} [Fintype V] [LinearOrder V] {G : V → V → Prop} [DecidableRel G]
  {P : Finset (Pair V)} {U Z : Finset V} {w y : Weights V} {B ρ L : ℝ} {m k : ℕ}

/-- All prefixes, with the actual update and sampled pair. The result records
the number of strict cap increases and the final active set. -/
inductive History (G : V → V → Prop) [Fintype V] [LinearOrder V] [DecidableRel G] (ρ : ℝ) :
    Finset (Pair V) → Finset V → Weights V → ℝ → ℕ → Finset V → Prop where
  | stop {P U w B : _} : History G ρ P U w B 0 U
  | more {P U w B z b k Z : _} (change : Update G ρ P U w B z b)
      (t : Trial P z (dist G z)) (i : t.law.I)
      (next : History G ρ (tail P (t.law.out i))
        (rem U z (dist G z) (t.law.out i)) z b k Z) :
      History G ρ P U w B (k + if B < b then 1 else 0) Z

theorem traces {p : Law (Finset V)} (run : Run G ρ P U w B p) :
    ∀ i : p.I, ∃ k, History G ρ P U w B k (p.out i) := by
  induction run with
  | done => exact fun _ => ⟨_,.stop⟩
  | draw u t q _ ih =>
    intro i
    obtain ⟨k,h⟩ := ih i.1 i.2
    exact ⟨_,.more u t i.1 h⟩

theorem frozen (h : History G ρ P U w B k Z) (v : OK G P U w B)
    (hp : 0 < ρ) (e : W P U w = 0) : k = 0 := by
  induction h with
  | stop => rfl
  | @more P U w B z b k Z u t i prev ih =>
    cases u with
    | stay =>
      have z := v.shrink (erase_subset (t.law.out i).1 P)
        (sdiff_subset (t:=loss U w (dist G w) (t.law.out i)))
      have r := ih z (le_antisymm ((W_mono v (erase_subset ..) sdiff_subset).trans_eq e) (W_nn z))
      simp [r]
    | adopt y switch => exact (switch.not_ge (e.trans_le (mul_nonneg hp.le (W_nn y.valid)))).elim

theorem bound (h : History G ρ P U w B k Z) (v : OK G P U w B)
    (hb : 0 < B) (hp : 0 < ρ) (e : W P U w < ρ^m) : k ≤ m+1 := by
  induction h generalizing m with
  | stop => omega
  | @more P U w B z b k Z u t i prev ih =>
    cases u with
    | stay =>
      simp only [lt_self_iff_false,↓reduceIte,Nat.add_zero]
      exact ih (v.shrink (erase_subset ..) sdiff_subset) hb
        ((W_mono v (erase_subset ..) sdiff_subset).trans_lt e)
    | adopt y switch =>
      rw [ite_eq_left (show B < 4*B by linarith)]
      have z := y.valid.shrink (erase_subset (t.law.out i).1 P) (sdiff_subset (t:=loss U z (dist G z) (t.law.out i)))
      cases m with
      | zero =>
        rw [pow_zero] at e
        have zero := min_zero v hb.le y e
        have z' := frozen prev z hp
          (le_antisymm ((W_mono y.valid (erase_subset ..) sdiff_subset).trans_eq zero) (W_nn z))
        omega
      | succ m =>
        rw [pow_succ'] at e
        have r := ih z (by positivity)
          ((W_mono y.valid (erase_subset ..) sdiff_subset).trans_lt
            (lt_of_mul_lt_mul_left (switch.trans e) hp.le))
        omega

def limit (n : ℕ) := (3*(n.log2+1))/n.log2.log2 + 1

theorem sufficient {n : ℕ} (hn : 4 ≤ n) : (n:ℝ)^3 < logTwo n ^ limit n := by
  have nn : n ≠ 0 := by omega
  have a : 2 ≤ n.log2 := (Nat.le_log2 nn).mpr hn
  have b : 1 ≤ n.log2.log2 := (Nat.le_log2 (by omega)).mpr a
  have low : (n.log2:ℝ) ≤ logTwo n := by
    apply le_csSup (bounded _)
    exact ⟨n.log2,1,by decide,by simpa using Nat.log2_self_le nn,by simp⟩
  have p : (2:ℝ)^n.log2.log2 ≤ logTwo n :=
    le_trans (by exact_mod_cast (Nat.log2_self_le (by omega : n.log2 ≠ 0))) low
  have q : (n.log2+1)*3 ≤ n.log2.log2 * limit n := by
    rw [Nat.mul_comm _ 3,limit]
    exact (Nat.lt_mul_div_succ _ b).le
  have z : (n:ℝ) < 2^(n.log2+1) := by exact_mod_cast (Nat.lt_log2_self (n:=n))
  apply lt_of_lt_of_le (pow_lt_pow_left₀ z (by positivity) (by decide : 3 ≠ 0))
  rw [← pow_mul]
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) q).trans
    ((pow_mul ..).le.trans (pow_le_pow_left₀ (by positivity) p _))

theorem lemma13 (hn : 4 ≤ Fintype.card V) (hl : 1 ≤ L)
    (h : History G (logTwo (Fintype.card V)) (P0 G L) univ (w0 L) (1/L) k Z) :
    k ≤ limit (Fintype.card V)+1 := by
  have l := zero_lt_one.trans_le hl
  exact bound h (Adaptive.start l) (by positivity) (log_pos (by omega))
    ((initial_mass hl).trans_lt (sufficient hn))
end Directed.Direct
