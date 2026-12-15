import OnlineReachabilityPreservers.RiverOverlap
import OnlineReachabilityPreservers.BayContact

/-! At the terminal vertex, the last label is forced on *all* landings
on the repeated path from sufficiently late positions. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Seat
open Finset River ForcedTurn
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {rows : Fin p → List (Fin n)} {R P : Fin p} {s t : Fin n}

/-- If an incoming return on P starts at or beyond the entrance at step
two of the competing walk, it has to finish along the direct path R.
Equality at the entrance is allowed. -/
theorem forced_end (meet : LinearMeet rows) (safe : NoDirectedComparisonTriangle rows)
    (free : BridgeFree (Before rows) 7)
    (w : OtherRowWalk rows R s t 7) (minimal : ∀ {l}, OtherRowWalk rows R s t l → 7 ≤ l)
    (start : P = w.row 2) (st : Before rows R s t)
    {b : Fin n} {B C D : Fin p} (on : b ∈ rows P)
    (late : (rows P).idxOf (w.vertex 2) ≤ (rows P).idxOf b)
    (back : EightReturn rows P b t B C D) : D = R := by
  obtain ⟨_,_,_,_,q,r,bq,qr,rt⟩ := back
  by_contra dr
  change D ≠ R at dr
  have cr : C ≠ R := by
    intro eq
    rw [eq] at qr
    exact one_off meet qr.2.1 st.2.1 rt dr
  have br : B ≠ R := by
    intro eq
    rw [eq] at bq
    exact two_off meet safe free bq.2.1 st.2.1 qr rt cr dr
  have enter : w.vertex 2 ∈ rows P := by rw [start]; exact (w.step 2 (by decide)).2.1
  have step : w.vertex 2 = b ∨ Before rows P (w.vertex 2) b := by
    rcases late.eq_or_lt with e|lt
    · exact .inl ((List.idxOf_inj enter).mp e)
    · exact .inr ⟨enter,on,lt⟩
  have rp : R ≠ P := by rw [start]; exact (w.step 2 (by decide)).1.symm
  have tail := pref br.symm (.inr bq) (finishStep cr.symm qr dr.symm (.inr rt))
  have short : Route rows R (w.vertex 0) t 6 :=
    pref (w.step 0 (by decide)).1.symm (.inr (w.step 0 (by decide)).2)
      (pref (w.step 1 (by decide)).1.symm (.inr (w.step 1 (by decide)).2)
        (pref rp step tail))
  rw [w.first] at short
  obtain ⟨l,le,⟨v⟩⟩ := short
  exact (by decide : ¬7 ≤ 6) ((minimal v).trans le)

/-- A return from u into t on P whose last label R is mandatory on all
returns from positions at least as late as u. -/
def Last (rows : Fin p → List (Fin n)) (t : Fin n) (R P : Fin p) : Prop :=
  ∃ u B C, u ∈ rows P ∧ EightReturn rows P u t B C R ∧
    ∀ b A E D, b ∈ rows P → (rows P).idxOf u ≤ (rows P).idxOf b →
      EightReturn rows P b t A E D → D = R

def Contact (rows : Fin p → List (Fin n)) (W : ℕ) (t : Fin n) (R P : Fin p) : Prop :=
  Forced rows W t R P ∧ Last rows t R P

theorem Contact.unique {Q : Fin p} (a : Contact rows W t R P)
    (b : Contact rows W t Q P) : R = Q := by
  obtain ⟨u,B,C,mu,ret,fu⟩ := a.2
  obtain ⟨v,E,F,mv,rev,fv⟩ := b.2
  rcases le_total ((rows P).idxOf u) ((rows P).idxOf v) with le|le
  · exact (fu v E F Q mv le rev).symm
  exact fv u B C R mu le ret

theorem contact (meet : LinearMeet rows) (safe : NoDirectedComparisonTriangle rows)
    (free : BridgeFree (Before rows) 7)
    (w : OtherRowWalk rows R s t 7) (minimal : ∀ {l}, OtherRowWalk rows R s t l → 7 ≤ l)
    (eq : w.row 2 = w.row 6) (start : P = w.row 2) (st : Before rows R s t)
    (same : (rows R).idxOf t/W = (rows R).idxOf s/W) (dep : Crossing rows W R t) :
    Contact rows W t R P := by
  have forced : Forced rows W t R P := by
    intro z B C D ret far
    have zs : Before rows R z s :=
      ⟨ret.1,st.1,lt_of_not_ge fun le =>
        (far.trans_eq same).not_ge (Nat.div_le_div_right le)⟩
    exact (terminal_contact meet safe free w (fun q => minimal q)
      (a:=2) (by decide) eq ret zs).2.trans start.symm
  refine ⟨forced,?_⟩
  obtain ⟨z,B,C,D,ret,far⟩ := dep
  have zs : Before rows R z s :=
    ⟨ret.1,st.1,lt_of_not_ge fun le =>
      (far.trans_eq same).not_ge (Nat.div_le_div_right le)⟩
  have bp := forced z B C D ret far
  subst B
  obtain ⟨_,rp,_,_,u,v,tu,uv,vz⟩ := ret
  obtain ⟨pc,pd,after⟩ := jump meet safe free w (fun q => minimal q) start tu uv vz zs st
  refine ⟨u,C,D,tu.2.1,⟨tu.1,pc,pd,rp.symm,v,z,uv,vz,zs.1,st.2.1,zs.2.2.trans st.2.2⟩,?_⟩
  intro b A E F on le back
  exact forced_end meet safe free w (fun q => minimal q) start st on (after.trans le) back

end OnlineReachabilityPreservers.Seat
