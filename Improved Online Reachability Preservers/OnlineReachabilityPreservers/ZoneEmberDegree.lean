import OnlineReachabilityPreservers.ZoneEmberFlat
import OnlineReachabilityPreservers.TerminalNineBands

/-! A single upper degree bound gives all four output bounds with a loss independent of the cutoff. Fewer paths and vertices are allowed in the degree witness. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Ember
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}
variable {W M K T s : ℕ}
open RowBand Comparison

def One (n p k M C : ℕ) :=
  ∃ v ≤ n, ∃ q ≤ p, ∃ out : Family v q, (∀ j, (out j).Nodup) ∧
    HalfBridgeFree (Before out) k ∧ M ≤ C * mass out ∧ mass out ≤ M ∧
    ∀ x, v * (occurrences (fun i => (out i).toFinset) x).card ≤ 4*M

def cost (C R : ℕ) := max (C*(2^20*R)) (TerminalNine.bandCost (3*C))

variable {C R : ℕ}

theorem One.clean (u : One n p (h+4) M C) (large : 2 ≤ h)
    (hn : 0 < n) (hp : 0 < p) (pos : 0 < M) (hr : 0 < R) (few : p^3 ≤ R^4*n^2) :
    Clean n p (h+4) M (cost C R) := by
  obtain ⟨v,hv,q,hq,out,nd,ok,retain,upper,deg⟩ := u
  have hq' : 0 < q := by
    by_contra! low
    have e : q = 0 := by omega
    subst q
    simp [mass] at retain
    omega
  have hc := Nat.pos_of_mul_pos_right (pos.trans_le retain)
  by_cases high : 2^20*R*max n q ≤ mass out
  case neg =>
    have small : M ≤ cost C R * max n p := calc
      _ ≤ C * (2^20*R*max n q) := retain.trans (Nat.mul_le_mul_left _ (le_of_not_ge high))
      _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul (le_max_left ..) (by omega)
    have pc := Nat.pos_of_mul_pos_right (pos.trans_le small)
    obtain ⟨a,ha,b,hb,cl,s,f,lo,hi,cap⟩ := Cascade.linear (k:=h+4) hn hp pos pc small
    exact ⟨a,ha,b,hb,cl,s,f.halfFree,lo,hi,cap⟩
  have r := region hr ((Nat.pow_le_pow_left hq 3).trans few) high
  obtain ⟨J,_,_,kept,s,f,fit,len,d,top,pay⟩ := width nd large ok r hn hq' (by omega) le_rfl
  have cap (x) : Fintype.card (Fin v) *
      (occurrences (fun j => (kept j).toFinset) x).card ≤ 4*M := by
    rw [Fintype.card_fin]
    exact (Nat.mul_le_mul_left _ (d x)).trans (deg x)
  have wide (j) : q*(kept j).length ≤ 4*M :=
    (Nat.mul_le_mul_left _ (len j)).trans
      ((Nat.mul_div_le ..).trans (Nat.mul_le_mul_left _ upper))
  obtain ⟨b,hb,next,ss,free,lo,hi,length,degree⟩ :=
    TerminalNine.take_slots s f hq' (by omega) wide cap
  have le : mass out ≤ 3 * ∑ i, (next i).length := by
    change 76*mass out ≤ _ + mass out at pay
    omega
  have paid : M ≤ 3*C * ∑ i, (next i).length := by
    rw [mul_comm 3,mul_assoc]
    exact retain.trans (Nat.mul_le_mul_left _ le)
  obtain ⟨a,ha,j,hj,cl,s',f',low,high',bounds⟩ := TerminalNine.from_caps ss free pos paid
    (hi.trans (top.trans upper)) length degree
  rw [Fintype.card_fin] at ha
  exact ⟨a,ha.trans hv,j,hj.trans (hb.trans hq),cl,s',f',
    low.trans (Nat.mul_le_mul_right _ (le_max_right ..)),high',bounds⟩

end OnlineReachabilityPreservers.Detour.Ember
