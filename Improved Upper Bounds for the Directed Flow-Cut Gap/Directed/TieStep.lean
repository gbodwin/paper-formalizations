import Directed.TiePolicy
namespace Directed.Ties
open Finset Adaptive Fair Maker
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    (s : Policy V) (past : List (Finset V)) (log : Log V)
    {P : Finset (Pair V)} {U : Finset V} {B L : ℚ} {w : Family V} {ρ : ℝ}
    {cmp : ℚ → ℚ → Bool}

def refresh (cmp : ℚ → ℚ → Bool) (P : Finset (Pair V)) (U : Finset V)
    (w : Family V) (B : ℚ) :=
  let z := propose s past log P U w B
  if cmp (weight P U w) (weight P U z) then (z,4*B) else (w,B)

theorem refresh_spec (h : Legal G s) (test : Test cmp ρ) (v : OK G P U (real w) B)
    (hb : (0:ℝ) ≤ B) :
    let e := refresh s past log cmp P U w B
    Update G ρ P U (real w) B (real e.1) e.2 := by
  have m := minimal G s past log h v hb
  have e : 0 ≤ weight P U w := (Rat.cast_nonneg (K:=ℝ)).mp (by rw [weight_cast]; exact W_nn v)
  have t : 0 ≤ weight P U (propose s past log P U w B) :=
    (Rat.cast_nonneg (K:=ℝ)).mp (by rw [weight_cast]; exact W_nn m.valid)
  have r := test _ _ e t
  rw [weight_cast,weight_cast] at r
  simp only [refresh,r]
  split
  · simp only [Rat.cast_mul,Rat.cast_ofNat]
    exact .adopt m (by assumption)
  · exact .stay m (le_of_not_gt (by assumption))

def play (cmp : ℚ → ℚ → Bool) :
    ℕ → Log V → Finset (Pair V) → Finset V → Family V → ℚ → Code (Finset V)
  | 0,_,_,U,_,_ => .emit U
  | n+1,h,P,U,w,B =>
    if live : P.Nonempty then
      let e := refresh s past h cmp P U w B
      draw G U e.1 P live (fun j Y => play cmp n ((j.val,Y)::h) (P.erase j.val) (U \ Y) e.1 e.2)
    else .emit U

theorem play_spec (h : Legal G s) (test : Test cmp ρ) (v : OK G P U (real w) B)
    (hb : (0:ℝ) ≤ B) {n : ℕ} (hn : P.card = n) :
    ∃ p, Run G ρ P U (real w) B p ∧ Printed G ρ P U (real w) B p ∧
      Matches (play G s past cmp n log P U w B) p (n*Fair.budget (Fintype.card V)) := by
  induction n generalizing log P U w B with
  | zero =>
    have z := card_eq_zero.mp hn
    subst P
    refine ⟨_,.done,.done,⟨trivial,Nat.zero_le _,fun F => ?_⟩⟩
    rw [Law.pure_mean]; rfl
  | succ n ih =>
    have live := card_pos.mp (show 0 < P.card by omega)
    let e := refresh s past log cmp P U w B
    have pick : Update G ρ P U (real w) B (real e.1) e.2 := refresh_spec G s past log h test v hb
    obtain ⟨v',b'⟩ := pick.valid v hb
    have small (j : ↥P) : (P.erase j.val).card = n := by rw [card_erase_of_mem j.property,hn]; omega
    choose q run ep m using fun (j : ↥P) (Y : Finset V) =>
      ih ((j.val,Y)::log) (v'.shrink (erase_subset _ _) (sdiff_subset (t:=Y))) b' (small j)
    rw [play,dite_eq_left live,Nat.succ_mul,add_comm]
    exact step_law v' live pick run ep m
end Directed.Ties
