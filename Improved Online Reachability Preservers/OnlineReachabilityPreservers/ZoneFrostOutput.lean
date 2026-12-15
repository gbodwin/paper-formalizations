import OnlineReachabilityPreservers.ZoneFrostReduction

/-! Use the upper-degree criterion at the selected mass. This avoids applying the final degree-band estimate with a growing parameter. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.RankMesh
open Detour RowBand Comparison Finset
open TerminalSequence (depth)
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn
variable {n p a g T R M : ℕ} {rows : Family n p}
def coefficient (a g R : ℕ) :=
  max (start a g) (scaleCost a g 1 * Ember.cost (2*charge (depth a)) R)
def loss (a g T R : ℕ) := coefficient a g R * power (depth a) T

theorem scale (a g T : ℕ) : scaleCost a g T = scaleCost a g 1 * power (depth a) T := by
  unfold scaleCost cost budget power
  rw [one_pow]
  ring

theorem indexed (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) (a+g+4))
    (pg : 0 < g) (fit : g*(g+1)+1 ≤ a+g+4) (hq : 0 < depth a)
    (hn : 0 < n) (hp : 0 < p) (pos : 0 < mass rows) (hr : 0 < R) (few : p^3 ≤ R^4*n^2)
    (ht : 0 < T) (size : heightRatio a g n p (mass rows) < 2^(T^(2^depth a))) :
    Clean n p (a+g+4) (mass rows) (loss a g T R) := by
  rcases reduce ss free pg fit hq hn ht size with small|⟨S,lower,upper,one⟩
  · have le : start a g ≤ loss a g T R :=
      (le_max_left ..).trans (Nat.le_mul_of_pos_right _ (by unfold power;positivity))
    have startPos : 0 < start a g := Nat.pos_of_mul_pos_right (pos.trans_le small)
    obtain ⟨v,hv,l,hl,out,nd,good,low,high,caps⟩ :=
      Cascade.linear (k:=a+g+4) hn hp pos (startPos.trans_le le)
        (small.trans (Nat.mul_le_mul le (le_max_left ..)))
    exact ⟨v,hv,l,hl,out,nd,good.halfFree,low,high,caps⟩
  have large : 2 ≤ a+g := by unfold depth at hq; omega
  obtain ⟨v,hv,l,hl,out,nd,good,low,high,caps⟩ :=
    one.clean large hn hp (Nat.pos_of_mul_pos_left (pos.trans_le lower)) hr few
  refine ⟨v,hv,l,hl,out,nd,good,lower.trans ((Nat.mul_le_mul_left _ low).trans ?_),
    high.trans upper,caps⟩
  rw [← mul_assoc]
  apply Nat.mul_le_mul_right
  rw [scale,mul_right_comm]
  exact Nat.mul_le_mul_right _ (le_max_right ..)

theorem literal (valid : LiteralHalf (a+g+4) rows)
    (pg : 0 < g) (fit : g*(g+1)+1 ≤ a+g+4) (hq : 0 < depth a)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass rows) (hr : 0 < R) (few : p^3 ≤ R^4*n^2)
    (ht : 0 < T) (size : heightRatio a g n p (mass rows) < 2^(T^(2^depth a))) :
    WindowRange.Output n p (a+g+4) (mass rows) (18*loss a g T R) := by
  exact WindowPair.Turn.distinct valid (by unfold depth at hq;omega) hn hp dense
    (indexed (fun i => (valid.2.1 i).2) valid.2.2 pg fit hq hn hp (hn.trans_le dense) hr few ht size)

end OnlineReachabilityPreservers.RankMesh
