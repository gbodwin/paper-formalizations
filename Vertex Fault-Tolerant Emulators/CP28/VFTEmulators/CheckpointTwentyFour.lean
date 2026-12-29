import VFTEmulators.BernFixed
namespace VFTEmulators.Bern
open Finset
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 600000

variable {V : Type} [DecidableEq V] [Fintype V] {G : Graph V} {N : V → Finset V}
  {x y : V} {F : Finset V} {d f : ℕ}
local notation "n₀" => Fintype.card V

theorem repaired (ok : Legal G d N) (hn : 0 < n₀)
    (hf : F.card ≤ f) (pos : 0 < f) (large : 2*f ≤ d) (cube : n₀*f ≤ d^3)
    (x y : V) :
    claim n₀ f ≤ prob (coins V) (min 1 (rate n₀ d)) (valid G N F x y) := by
  have small : claim n₀ f ≤ 1 := by unfold claim; exact sub_le_self _ (by positivity)
  rcases target (x:=x) (y:=y) ok hf large with done1|⟨T,sub,sz,win⟩
  · rw [surely _ _ done1];exact small
  have nn : 0 ≤ rate n₀ d := by
    have := Real.log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ n₀)
    unfold rate;positivity
  apply le_trans _ (fromHits (le_min zero_le_one nn) (min_le_left ..) sub win)
  rcases le_total (rate n₀ d) 1 with lp|lp
  · rw [min_eq_right lp]
    exact sub_le_sub_left (expMiss hn lp (quota hn cube sz)) 1
  rw [min_eq_left lp,sub_self,zero_pow (by
    have h : 0 < d^2 := Nat.pow_pos (by omega)
    omega : T.card ≠ 0),sub_zero]
  exact small

theorem printed_range (ok : Legal G d N) (hn : 0 < n₀)
    (hf : F.card ≤ f) (pos : 0 < f) (large : 2*f ≤ d) (cube : n₀*f ≤ d^3)
    (lp : rate n₀ d ≤ 1) (x y : V) :
    claim n₀ f ≤ prob (coins V) (rate n₀ d) (valid G N F x y) := by
  simpa only [min_eq_right lp] using repaired ok hn hf pos large cube x y

end
end VFTEmulators.Bern
