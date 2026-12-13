import OnlineReachabilityPreservers.TailPowers
import OnlineReachabilityPreservers.TailRows

/-! Restrict to the actual support of the long paths. Counting the last
label or counting early returns gives a family of equal lengths. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Tail
open Finset Comparison RowBand NarrowBudget
local notation "Before" => SourceAudit.BeforeIn
variable {n p h M R : ℕ}

def threshold (h : ℕ) := 11*(h+6) + price (h+4)*72

def flatCost (h : ℕ) := max (8*price (h+4)^2) (4*(294*25600))

theorem equal (rows : Family n p) (ss : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) (h+4)) (large : 2 ≤ h)
    (hn : 0 < n) (hp : 0 < p) (dense : threshold h*max n p < mass rows)
    (either : (price (h+4)*72)^4*(n^2*p^3) < mass rows^4 ∨
      160000*(h-1)*n^3*p^2 ≤ mass rows^4) :
    Flat n p (h+4) (mass rows) (flatCost h) := by
  rw [threshold,add_mul] at dense
  have height : 11*n*(h+6) ≤ mass rows := by
    rw [mul_right_comm]
    exact (Nat.mul_le_mul_left _ (le_max_left n p)).trans (by omega)
  have long : p ≤ mass rows :=
    (le_max_right n p).trans ((Nat.le_mul_of_pos_left _ (by omega : 0 < 11*(h+6))).trans (by omega))
  rcases either with few|many
  · rcases NarrowBudget.prepare ss free (by omega) hn hp long with small|ok
    · unfold NarrowBudget.Small at small
      omega
    exact ok.weaken (le_max_left ..)
  have raw : WideBudget.Clean true n p (h+4) (mass rows) :=
    Detour.Interior.regularization_list_frozen_half_interior rows ss large free hn hp height long many
  have positive := hp.trans_le long
  exact ((raw.output positive).flat positive).weaken (le_max_right ..)

theorem alternative (rows : Family n p) (ss : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) (h+4)) (large : 2 ≤ h)
    (positive : 0 < mass rows) (pr : 0 < R) (test : Fits n p (mass rows) R)
    (dense : 2*threshold h*max n p < mass rows) :
    Short n p (h+4) (mass rows) 2 (2*(scale h*R)) ∨
      Flat n p (h+4) (mass rows) (2*flatCost h) := by
  rcases rows_or_tail (C:=scale h*R) rows ss free positive with short|⟨T,sub,share,tiny⟩
  · exact Or.inl short
  right
  let u := (T.image Prod.snd).card
  let v := (T.image Prod.fst).card
  have nu : u ≤ n := by simpa using card_le_univ (T.image Prod.snd)
  have pv : v ≤ p := by simpa using card_le_univ (T.image Prod.fst)
  have nonempty : T.Nonempty := card_pos.mp (by omega)
  have hu : 0 < u := card_pos.mpr (nonempty.image _)
  have hv : 0 < v := card_pos.mpr (nonempty.image _)
  obtain ⟨cut,simple,ok,count⟩ :=
    power_restrict_incidences (half:=true) (k:=h+4) rows ss free T sub
  change mass cut = T.card at count
  change mass rows < 2*T.card at share
  have size : threshold h*max u v < mass cut := by
    rw [mul_assoc] at dense
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (max_le_max nu pv)) (by omega)
  have choice := concentrated_test test pr nu pv tiny share
  rw [← count] at choice
  obtain ⟨a,ha,b,hb,l,q,r,lower,output⟩ := equal cut simple ok large hu hv size choice
  refine ⟨a,ha.trans nu,b,hb.trans pv,l,q,r,?_,output⟩
  rw [mul_assoc]
  omega

end OnlineReachabilityPreservers.Tail
