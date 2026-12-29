import VFTEmulators.JointBridge

namespace VFTEmulators.Bern
open Finset
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 800000

variable {V : Type} [DecidableEq V] [Fintype V] {G : Graph V} {N : V → Finset V}
  {x y : V} {F : Finset V} {d f : ℕ} {four : Bool}
local notation "n₀" => Fintype.card V

def testKey (G : Graph V) (N : V → Finset V) (d : ℕ) (four : Bool) (k : Key V f)
    (A : Graph V) :=
  (unpack k).card ≤ f → k.2.1 ∉ unpack k → k.2.2 ∉ unpack k →
  dense G d k.2.1 → dense G d k.2.2 → bridge G N four (unpack k) k.2.1 k.2.2 A

theorem oneKey (ok : Legal G d N) (hn : 2 ≤ n₀) (hf : 1 ≤ f) (h : scaleOK four n₀ f d)
    (k : Key V f) :
    1-1/(n₀:ℝ)^exponent f ≤ prob (coins V) (chance four n₀ d) (testKey G N d four k) := by
  by_cases e : (unpack k).card ≤ f ∧ k.2.1 ∉ unpack k ∧ k.2.2 ∉ unpack k ∧
      dense G d k.2.1 ∧ dense G d k.2.2
  · unfold testKey
    simpa [e.1,e.2.1,e.2.2.1,e.2.2.2.1,e.2.2.2.2] using
      densePair ok hn hf h e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2
  rw [surely (P:=testKey G N d four k) _ _ (fun _ a b c u v => (e ⟨a,b,c,u,v⟩).elim)]
  exact sub_le_self _ (by positivity)

theorem allKeys (ok : Legal G d N) (A : Graph V)
    (a : ∀ k : Key V f, testKey G N d four k A) : Additive G (output N A) f (slack four) := by
  apply dense_suffices (dense G d) (fun u v e l => (light ok u v e l).mono subset_union_left)
  intro F sz x y hx hy dx dy
  obtain ⟨c,eq⟩ := pack F sz x y hx
  have w := a (c,x,y)
  unfold testKey at w
  rw [eq] at w
  exact w sz hx hy dx dy

theorem simultaneous (ok : Legal G d N) (hn : 2 ≤ n₀) (hf : 1 ≤ f) (h : scaleOK four n₀ f d) :
    1-1/(n₀:ℝ) ≤ prob (coins V) (chance four n₀ d)
      (fun A => Additive G (output N A) f (slack four)) := by
  refine le_trans ?_ (combine (le_min zero_le_one (rawPos four d hn)) (min_le_left ..)
    _ _ (allKeys ok) (oneKey ok hn hf h))
  rw [cases_count,Nat.cast_pow,mul_one_div]
  apply sub_le_sub_left
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_succ]
  exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ n₀ by omega))
    (show f+2+1 ≤ exponent f from le_max_right ..)

end
end VFTEmulators.Bern
