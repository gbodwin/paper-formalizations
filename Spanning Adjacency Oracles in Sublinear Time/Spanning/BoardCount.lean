import Spanning.BoardFreeze
import Spanning.PortMass
import Spanning.Resample

namespace Spanning.Lower.Exposure.Blocks
open Finset
variable {n b s h p q k u : ℕ} {V : Type} [Fintype V]
    (D : Blocks n b V s h) (P : Scheme n p q)

theorem lost (X : Board b V s) :
    (∑ j, (D.losses X j P).card) ≤ P.coins.card*p := by
  have a (i : P.Seed) : (∑ j, if j ∈ D.seen X (P.program i) then 1 else 0) ≤ p := by
    rw [← sum_filter]
    simpa using D.few X (P.program i)
  simp only [losses,Spanning.Lower.filter_sum]
  rw [sum_comm]
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using
    sum_le_sum (s := P.coins) (fun i _ => a i)

variable [DecidableEq V]

theorem per_input (j : Fin b) (X : Board b V s) (a : PortPair V s)
    (sz : Fintype.card V = 2*h) (hp : 4 ≤ h)
    (odd : h*(s*s) = 2*u+1)
    (size : (24*(q*(s*s))+1)*(2*(q*(s*s))+3)+(2*(q*(s*s))+3) ≤ h)
    (ok : ∀ I : Input n, 2*P.coins.card ≤ 3*(wins P I k false).card) :
    P.coins.card*(pool V s).card ≤
      2*(∑ w ∈ pool V s, D.actual (Function.update X j w) j P a) +
      2*(D.losses X j P).card*(pool V s).card := by
  let A := fun r i => D.score X j (D.reader X j P a r i)
  have g := port_mass sz hp odd a P.coins A (e := (D.losses X j P).card)
    (fun r _ i _ => D.board_gap X j _ a r size)
    (fun r _ w m => D.force X j P a r w m ok)
  exact g.trans (Nat.add_le_add
    (Nat.mul_le_mul_left 2 (sum_le_sum fun w _ => D.honest X j P a w)) (le_refl _))

theorem per_port (j : Fin b) (a : PortPair V s)
    (sz : Fintype.card V = 2*h) (hp : 4 ≤ h)
    (odd : h*(s*s) = 2*u+1) (live : (pool V s).Nonempty)
    (size : (24*(q*(s*s))+1)*(2*(q*(s*s))+3)+(2*(q*(s*s))+3) ≤ h)
    (ok : ∀ I : Input n, 2*P.coins.card ≤ 3*(wins P I k false).card) :
    (boards (pool V s) b).card*P.coins.card ≤
      2*(∑ X ∈ boards (pool V s) b, D.actual X j P a) +
      2*(∑ X ∈ boards (pool V s) b, (D.losses X j P).card) :=
  average_redraw _ live j (fun X => D.actual X j P a) (fun X => (D.losses X j P).card)
    P.coins.card (fun X _ => D.per_input P j X a sz hp odd size ok)

end Spanning.Lower.Exposure.Blocks

namespace Spanning.Lower.Exposure.Blocks
open Finset
variable {n b s h p q k : ℕ} {V : Type} [Fintype V]
    (D : Blocks n b V s h) (X : Board b V s) (P : Scheme n p q)

abbrev Tests (b : ℕ) (V : Type) (s : ℕ) := Fin b × PortPair V s

noncomputable def readout (i : P.Seed) (z : Tests b V s) :=
  let e := D.edge z.1 z.2 (reply z.2 (X z.1))
  respond (D.input X) (P.program i) e.1 e.2

theorem good_seed (i : P.Seed) (good : Correct (D.input X) (P.program i) k false) :
    yes univ (D.readout X P i) ≤ 2*k := by
  obtain ⟨H,_,size,ans⟩ := good
  apply le_trans _ ((D.sparse X H).trans (Nat.mul_le_mul_left 2 size))
  apply card_le_card
  intro z m
  exact mem_filter.mpr ⟨mem_univ _,(ans _ _ (by simp)).mp (mem_filter.mp m).2⟩

theorem upper (ok : 2*P.coins.card ≤ 3*(wins P (D.input X) k false).card) :
    3*(∑ z : Tests b V s, D.actual X z.1 P z.2) ≤
      P.coins.card*(6*k+Fintype.card (Tests b V s)) := by
  classical
  let B := fun i => ¬ Correct (D.input X) (P.program i) k false
  have rare : 3*(P.coins.filter B).card ≤ P.coins.card := by
    have g := card_filter_add_card_filter_not (s := P.coins)
      (fun i => Correct (D.input X) (P.program i) k false)
    unfold B
    unfold wins at ok
    omega
  have each (i : P.Seed) :
      yes univ (D.readout X P i) ≤ 2*k+if B i then Fintype.card (Tests b V s) else 0 := by
    split
    · exact (card_le_univ _).trans (Nat.le_add_left ..)
    · rename_i good
      exact D.good_seed X P i (not_not.mp good)
  have g := sum_le_sum (s := P.coins) (fun i _ => each i)
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
      Nat.cast_id,Nat.cast_id,transpose_yes] at g
  change 3*(∑ z : Tests b V s, yes P.coins (fun i => D.readout X P i z)) ≤ _
  linarith [Nat.mul_le_mul_right (Fintype.card (Tests b V s)) rare]

end Spanning.Lower.Exposure.Blocks

namespace Spanning.Lower.Exposure.Blocks
open Finset
variable {n b s h p q k u : ℕ} {V : Type} [Fintype V]
    (D : Blocks n b V s h) (P : Scheme n p q)

theorem total_loss (X : Board b V s) :
    (∑ z : Tests b V s, (D.losses X z.1 P).card) ≤
      P.coins.card*p*Fintype.card (PortPair V s) := by
  unfold Tests
  rw [← univ_product_univ,sum_product]
  simp only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,← mul_sum]
  rw [mul_comm (P.coins.card*p)]
  exact Nat.mul_le_mul_left _ (D.lost P X)

variable [DecidableEq V]

include D in
theorem finite_count (sz : Fintype.card V = 2*h) (hp : 4 ≤ h)
    (odd : h*(s*s) = 2*u+1) (live : (pool V s).Nonempty)
    (size : (24*(q*(s*s))+1)*(2*(q*(s*s))+3)+(2*(q*(s*s))+3) ≤ h)
    (ok : ∀ I : Input n, 2*P.coins.card ≤ 3*(wins P I k false).card) :
    b*Fintype.card (PortPair V s) ≤ 12*k+6*p*Fintype.card (PortPair V s) := by
  let U := boards (pool V s) b
  let Z := Tests b V s
  let m := Fintype.card (PortPair V s)
  have tests : Fintype.card Z = b*m := by
    change Fintype.card (Fin b × PortPair V s) = _
    rw [Fintype.card_prod,Fintype.card_fin]
  have l := sum_le_sum (s := (univ : Finset Z))
    (fun z _ => D.per_port P z.1 z.2 sz hp odd live size ok)
  have r := sum_le_sum (s := U) (fun X _ => D.upper X P (ok (D.input X)))
  have t := sum_le_sum (s := U) (fun X _ => D.total_loss P X)
  rw [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,tests,sum_add_distrib,← mul_sum,
      ← mul_sum,sum_comm (s := univ) (t := U),sum_comm (s := univ) (t := U)] at l
  rw [← mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id] at r
  rw [sum_const,nsmul_eq_mul,Nat.cast_id] at t
  have e : Fintype.card (Tests b V s) = b*Fintype.card (PortPair V s) := tests
  rw [e] at r
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (card_pos.mpr (boards_live live b))
    (card_pos.mpr P.live))
  unfold m U at *
  linarith only [l,r,t]

end Spanning.Lower.Exposure.Blocks
