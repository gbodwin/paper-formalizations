import OnlineReachabilityPreservers.TerminalScheduleBudget
import OnlineReachabilityPreservers.TerminalScheduleCopies
import OnlineReachabilityPreservers.WindowRangeMaximum

/-! At each fixed half cutoff and p³ ≤ n² the loss is sublogarithmic in
the number of paths. Enlarging the path budget incurs a second factor. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.TerminalSequence
open Finset RowBand Comparison AllCrossings Detour TerminalCut
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn
variable {n p h T r : ℕ} {rows : Family n p}

def exponent (h : ℕ) := RankSchedule.power (depth h) (depth h+1)
def charge (h T : ℕ) := 4*fee h * price h T
def finalLoss (h A r : ℕ) :=
  max (WindowRange.loss h A r) (24*A*spreadLoss (16*(24*A)*r))

def loss (h T r : ℕ) := finalLoss h (charge h T) r

theorem charge_pos (h : ℕ) (ht : 0 < T) : 0 < charge h T := by
  unfold charge fee price RankSchedule.budget
  positivity

theorem fee_le (h : ℕ) (ht : 0 < T) :
    4*fee h ≤ loss h T r := by
  have live : 0 < price h T := by unfold price RankSchedule.budget; positivity
  have high : 0 < spreadLoss (16*(24*charge h T)*r) := by unfold spreadLoss; positivity
  apply le_trans _ (le_max_right ..)
  exact ((Nat.le_mul_of_pos_right _ live).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 24))).trans (Nat.le_mul_of_pos_right _ high)


/-- The same final splitting and trimming argument accepts any uniform
selection and a preliminary cycle exclusion of cost F. -/
theorem with_selection {a g F C H : ℕ}
    (strategy : Select (depth a) H C) (ht : 0 < C) (hf : 0 < F)
    (prune : ∀ part : Family n p, (∀ i, (part i).Nodup) → HalfBridgeFree (Before part) (a+g+4) →
      ∃ thin : Family n p, (∀ i, (thin i).Sublist (part i)) ∧ mass part ≤ F*mass thin ∧
        NoCycle thin g)
    (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) (a+g+4))
    (lo : 2 ≤ a+g) (hn : 0 < n) (hp : 0 < p) (pos : 0 < mass rows) (hr : 0 < r)
    (fit : WindowRange.Room n p (mass rows) (a+g) (4*fee a*F*C) r)
    (size : p < H) :
    Clean n p (a+g+4) (mass rows) (finalLoss (a+g) (4*fee a*F*C) r) := by
  let A := 4*fee a*F*C
  have feePos : 0 < A := by unfold A fee; positivity
  have lower : 4*fee a*F ≤ finalLoss (a+g) A r := by
    have high : 0 < spreadLoss (16*(24*A)*r) := by unfold spreadLoss; positivity
    exact le_trans (((Nat.le_mul_of_pos_right _ ht).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 24))).trans
      (Nat.le_mul_of_pos_right _ high)) (le_max_right ..)
  by_cases small : mass rows ≤ finalLoss (a+g) A r * max n p
  · obtain ⟨v,hv,q,hq,out,nd,good,low,upper,caps⟩ :=
      Cascade.linear (k:=a+g+4) hn hp pos (lt_of_lt_of_le (by unfold fee; positivity) lower) small
    exact ⟨v,hv,q,hq,out,nd,good.halfFree,low,upper,caps⟩
  obtain ⟨part₀,in₀,paid₀,cut₀⟩ := reserve a ss
  obtain ⟨part,sub,keep₀,safe⟩ := prune part₀ (fun i => (in₀ i).nodup (ss i))
    (localOrderAdmissible_of_sublist (half:=true) ss in₀ free)
  have inside i := (sub i).trans (in₀ i)
  have fund : mass rows ≤ 4*fee a*F * mass part := by
    rw [mul_assoc (4*fee a)]
    exact paid₀.trans (Nat.mul_le_mul_left _ keep₀)
  have cut : ∀ t, tested a t → Reserved rows part t := by
    intro t good i v R on possible
    obtain ⟨S,l,le,w,off⟩ := cut₀ t good ((sub i).subset on) possible
    refine ⟨S,l,le,w,fun j m => ?_⟩
    exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero
      ((sub j).length_le.trans (by rw [off j m]; exact le_rfl)))
  have big : n ≤ mass part := by
    by_contra! low
    exact small (fund.trans (Nat.mul_le_mul lower (low.le.trans (le_max_left ..))))
  have limit (v) :
      (occurrences (fun i => (part i).toFinset) v).card / (mass part/n) < H := by
    have cnt : (occurrences (fun i => (part i).toFinset) v).card ≤ p := by
      simpa using card_le_univ (occurrences (fun i => (part i).toFinset) v)
    exact ((Nat.div_le_self ..).trans cnt).trans_lt size
  obtain ⟨D,wide,q,out,projected,nd,valid,cap,selected,room⟩ :=
    realize strategy safe ss inside free cut hn big limit
  let V := Σₗ v : Fin n, Fin (q v)
  let S := ∑ i, (out i).length
  have count : Fintype.card V * D ≤ 4 * mass part := by
    simpa only [V,mass,Fintype.card_lex,Fintype.card_sigma,Fintype.card_fin] using room
  have upper : S ≤ mass part := sum_le_sum fun i _ => by simpa using (projected i).length_le
  have top : mass part ≤ mass rows := sum_le_sum fun i _ => (inside i).length_le
  have keep : mass rows ≤ A * S := by
    rw [show A = 4*fee a*F*C from rfl,mul_assoc (4*fee a*F)]
    exact fund.trans (Nat.mul_le_mul_left _ selected)
  obtain ⟨B,card,kept,simple,good,large,under,degree⟩ := trim nd valid hn big wide cap count
  have cardB : Fintype.card B ≤ n := by simpa only [Fintype.card_coe] using card
  have budget := WindowRange.range lo feePos hr fit
    (keep.trans (Nat.mul_le_mul (by unfold WindowRange.selection; omega)
      (large.trans (Nat.mul_le_mul_right _ (by decide : 8 ≤ 64200)))))
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ (le_max_left ..)) (lt_of_not_ge small))
  obtain ⟨l,hl,result,base,allowed,left,right,len,deg⟩ :=
    WindowPair.fit_scale hr simple good hp lo cardB budget (under.trans upper) degree
  have paid : mass rows ≤ 24*A * mass result := by
    refine keep.trans ((Nat.mul_le_mul_left _ (large.trans (Nat.mul_le_mul_left _ left))).trans_eq ?_)
    unfold mass
    ring
  have live : 0 < mass result := Nat.pos_of_mul_pos_left (pos.trans_le paid)
  have spaced := WindowRange.spread base (Nat.mul_pos (by positivity) hr)
    (top.trans paid) len deg
  obtain ⟨v,hv,w,hw,clean,nd',ok',take,le,caps⟩ :=
    regularization_of_spread (half:=true) (k:=a+g+4) base allowed live spaced
  refine ⟨v,hv.trans cardB,w,hw.trans hl,clean,nd',ok',?_,le.trans (right.trans top),caps⟩
  refine (paid.trans (Nat.mul_le_mul_left _ take)).trans ?_
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (le_max_right ..)

/-- The width schedule applies with the same half cutoff on both sides.
The size parameter T may be chosen with T^exponent just above log₂ p. -/
theorem indexed (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) (h+4))
    (lo : 2 ≤ h) (hn : 0 < n) (hp : 0 < p) (pos : 0 < mass rows)
    (hr : 0 < r) (ht : 0 < T) (fit : WindowRange.Room n p (mass rows) h (charge h T) r)
    (size : p < 2^(T^exponent h)) :
    Clean n p (h+4) (mass rows) (loss h T r) := by
  have safe (part : Family n p) : NoCycle part 0 := by
    intro i x y a edge back _ _ small
    have nil := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero small)
    subst a
    cases back
    exact listBefore_ne edge rfl
  have strat : Select (depth h) (2^(T^exponent h)) (price h T) :=
    fun sets A B order top hn dense mass => RankSchedule.select sets A B order top hn dense mass ht
  have pr : 0 < price h T := by unfold price RankSchedule.budget; positivity
  simpa only [mul_one,Nat.add_zero,loss,charge] using
    (with_selection (a:=h) (g:=0) strat pr (show 0 < 1 by decide)
      (fun part _ _ => ⟨part,fun _ => List.Sublist.refl _,by simp,safe part⟩)
      ss free lo hn hp pos hr (by simpa only [mul_one,Nat.add_zero,charge] using fit) size)

end OnlineReachabilityPreservers.TerminalSequence
