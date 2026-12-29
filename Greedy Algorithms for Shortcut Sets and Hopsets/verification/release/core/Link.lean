import GreedyRAM
import PrintedScale
import Threshold

namespace ShortcutRAM
open GreedyShortcuts GreedyShortcuts.AnchoredCache
open GreedyShortcuts.ChainForwardScore GreedyShortcuts.DirectedPaths

/-- Uniform range for word values, including counters and packed addresses. -/
theorem fits (c : Config) :
    2^150 * (c.n+c.input.size+2)^6 < c.modulus := by
  let k := (c.n+c.input.size+2).log2
  have h : c.n+c.input.size+2 < 2^(k+1) := Nat.lt_log2_self
  have hh := Nat.mul_le_mul_left (2^150) (Nat.pow_le_pow_left h.le 6)
  rw [← pow_mul,← pow_add] at hh
  exact lt_of_le_of_lt hh (Nat.pow_lt_pow_right (by decide) (by unfold Config.bits; dsimp [k]; omega))

theorem narrow {c : Config} {x : ℕ} (h : x ≤ 2^150 * (c.n+c.input.size+2)^6) :
    word c x = x := (word_eq c x).trans (Nat.mod_eq_of_lt (h.trans_lt (fits c)))

/-- Evaluate the exact machine operation on two sentinel-coded options.
When either route is absent, n+1 minus at most one cannot improve old. -/
theorem machine_cell (c : Config) (m : Mem) (o a b h : E)
    (p q : Option ℕ) (ho : o.eval c m ≤ c.n)
    (hp : a.eval c m = p.getD (c.n+1)) (hq : b.eval c m = q.getD (c.n+1))
    (hc : h.eval c m ≤ 1) (ha : a.eval c m ≤ c.n+1) (hb : b.eval c m ≤ c.n+1) :
    (cell o a b h).eval c m =
      match p,q with
      | some i, some j => min (o.eval c m) (i+j-h.eval c m)
      | _, _ => o.eval c m := by
  have hpow := Nat.le_self_pow (by decide : 6 ≠ 0) (c.n+c.input.size+2)
  have fit (x : ℕ) (hx : x ≤ 2*(c.n+1)) : word c x = x := narrow (by omega)
  change word c (min (o.eval c m) (word c (word c (a.eval c m+b.eval c m)-h.eval c m))) = _
  rw [fit (a.eval c m+b.eval c m) (by omega),fit (_-_) (by omega),fit (min _ _) (by omega)]
  cases p <;> cases q <;> simp only [Option.getD_none, Option.getD_some] at hp hq ⊢ <;> omega

/-- The actual loop budget admits one final test after all active moves
of the reference scorer, for every legal cover at the printed scale. -/
theorem fuel_sufficient {n m U : ℕ} (T : ChainDistance.Context (Fin n) (Fin m))
    (edge : Fin n → Fin n → Bool) (he : ∀ u v, edge u v = true ↔ T.G u v)
    (ho : ∀ u v, u ≠ v → edge u v = true → u < v)
    (D : ℕ) (hD : 2 ≤ D) (hN : n ≤ (D+1)^3) (hm : m ≤ 8*D^2)
    (hcover : ChainCover.IsCover T U) :
    (result (ChainForwardScore.prepare T edge) D).activeSteps+1 ≤
      min ((2^130+3)*(n+1)) (n*n+1) := by
  have hb := (original_algorithm T edge he ho D hD hN hm hcover).2.2.2.1
  have hr := (certified_run T edge he ho D hD).2.2.2.1
  have hn : (result (ChainForwardScore.prepare T edge) D).edges.card ≤ n*n := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using
      (Finset.card_le_univ (result (ChainForwardScore.prepare T edge) D).edges)
  omega

/-- Quantified form of the proposed stopping condition. -/
theorem phase_exit {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (T : ChainDistance.Context V C) (D L : ℕ) (hL : 0 < L)
    (hD : 2 ≤ D) (hN : Fintype.card V ≤ (D+1)^3)
    (H : ℕ → Finset (V × V)) (hs : T.stopped L (H 0))
    (legal : ∀ i, H i ⊆ candidates T.G)
    (greedyStep : ∀ i, ¬ T.stopped D (H i) → ∀ e ∈ candidates T.G,
      T.potential (H (i+1)) ≤ T.potential (insert e (H i))) :
    ∃ i ≤ 2^129*T.important.card/L^2, T.stopped (max D (L/2)) (H i) := by
  let b := 2^129*T.important.card/L^2
  by_contra! h
  have live (i : ℕ) (hi : i < b+1) := h i (Nat.le_of_lt_succ hi)
  have hb := T.active_phase D L (b+1) hD hN H hs (fun i _ => legal i)
    (fun i hi => greedyStep i fun hx => live i hi fun p hp =>
      (hx p hp).trans (le_max_left _ _)) live
  rw [show (b+1)*L^3 = (b+1)*L^2*L by ring] at hb
  have hle : b+1 ≤ b := (Nat.le_div_iff_mul_le (by positivity : 0 < L^2)).mpr
    (Nat.le_of_mul_le_mul_right hb hL)
  omega
end ShortcutRAM

namespace ShortcutRAM

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem coefficient : program.cost.k < 2^141 := by decide +kernel

theorem whole_program (n : ℕ) (records : Records) (hn : 8 ≤ n) :
    (run n records).2 ≤ 20*records.size+2^147*n^5 := by
  have h := Nat.mul_le_mul coefficient.le (Nat.pow_le_pow_left (show n+1 ≤ 2*n by omega) 5)
  rw [mul_pow,← mul_assoc] at h
  have h1 : 1 ≤ n^5 := Nat.one_le_pow 5 n (by omega)
  exact (all_stages n records).trans (by omega)
end ShortcutRAM
