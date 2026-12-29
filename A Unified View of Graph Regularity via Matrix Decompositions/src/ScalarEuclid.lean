import ScalarZero
namespace GraphRegularity.Gate.Euclid
inductive State where
  | check (a : Tape) (u : Nonzero.State)
  | erase (a b : Tape)
  | divide (u : Divider.State)
  | clear (a b q : Tape)
  | done (a : Tape)
deriving Repr
def start (a b : Tape) := State.check a (Nonzero.start b)
def step : State → Option State
  | .check a u =>
    match Nonzero.step u with
    | some v => some (.check a v)
    | none => match u with
      | .done b true => some (.divide (.init a b [] []))
      | .done b false => some (.erase a b)
      | _ => none
  | .divide u =>
    match Divider.step u with
    | some v => some (.divide v)
    | none => match u with
      | .done q r b => some (.clear b r q)
      | _ => none
  | .erase a (_::b) => some (.erase a b)
  | .erase a [] => some (.done a)
  | .clear a b (_::q) => some (.clear a b q)
  | .clear a b [] => some (start a b)
  | _ => none

def pass (w : ℕ) := Nonzero.time w + (Divider.budget w + (w+1+1)+1)
theorem eraseT (a b : Tape) : Trace step (b.length+1) (.erase a b) (.done a) := by
  induction b with
  | nil => exact .cons rfl (.refl _)
  | cons _ _ ih => exact .cons rfl ih
theorem clearT (a b q : Tape) : Trace step (q.length+1) (.clear a b q) (start a b) := by
  induction q with
  | nil => exact .cons rfl (.refl _)
  | cons _ _ ih => exact .cons rfl ih

theorem stop (a b : Tape) (h : val b = 0) : Within step (pass b.length) (start a b) (.done a) := by
  have p := (Nonzero.test b).lift (g := step) (.check a) (by intro x y e; simp only [step,e])
  rw [h] at p
  have t : Trace step (Nonzero.time b.length + (b.length+1+1)) (start a b) (.done a) :=
    p.trans (.cons rfl (eraseT a b))
  exact (Within.exactT t).mono (by unfold pass; omega)

theorem turn (a b : Tape) (h : a.length = b.length) (p : 0 < val b) :
    ∃ r : Tape, r.length = b.length ∧ val r = val a % val b ∧
      Trace step (pass b.length) (start a b) (start b r) := by
  obtain ⟨q,r,lq,lr,_,v,t⟩ := Divider.division a b h p
  have x := (Nonzero.test b).lift (g := step) (.check a) (by intro i j e; simp only [step,e])
  rw [decide_eq_true p] at x
  have y := t.lift (g := step) State.divide (by intro i j e; simp only [step,e])
  have z := clearT b r q
  rw [lq] at z
  exact ⟨r,lr,v,x.trans (.cons rfl (y.trans (.cons rfl z)))⟩

theorem recur (a b r : Tape) (h : val r = val a % val b) :
    (val a).gcd (val b) = (val b).gcd (val r) := by
  rw [h,Nat.gcd_comm (val a),Nat.gcd_rec (val b) (val a),Nat.gcd_comm (val a % val b)]

theorem run (a b : Tape) (h : a.length = b.length) (k : ℕ) (hb : val b < 2^k) :
    ∃ d : Tape, d.length = b.length ∧ val d = (val a).gcd (val b) ∧
      Within step ((2*k+1)*pass b.length) (start a b) (.done d) := by
  induction k generalizing a b with
  | zero =>
    have z : val b = 0 := by rw [pow_zero] at hb; omega
    exact ⟨a,h,by simp [z],by simpa using stop a b z⟩
  | succ k ih =>
    have eq : (2*(k+1)+1)*pass b.length =
        pass b.length+(pass b.length+(2*k+1)*pass b.length) := by ring
    rw [eq]
    by_cases z : val b = 0
    · exact ⟨a,h,by simp [z],(stop a b z).mono (by omega)⟩
    have p := Nat.pos_of_ne_zero z
    obtain ⟨r,lr,vr,t⟩ := turn a b h p
    rw [recur a b r vr]
    by_cases u : val r = 0
    · have g := stop b r u
      rw [lr] at g
      exact ⟨b,rfl,by simp [u],(Within.exactT t).trans (g.mono (by omega))⟩
    obtain ⟨s,ls,vs,v⟩ := turn b r lr.symm (Nat.pos_of_ne_zero u)
    rw [recur b r s vs]
    have lt : val r < val b := vr ▸ Nat.mod_lt _ p
    have sh := Machine.shrink (Nat.pos_of_ne_zero u) lt
    rw [pow_succ] at hb
    obtain ⟨d,ld,e,q⟩ := ih r s ls.symm (by omega)
    rw [ls,lr] at q
    rw [lr] at v
    exact ⟨d,ld.trans (ls.trans lr),e,(Within.exactT t).trans ((Within.exactT v).trans q)⟩
end GraphRegularity.Gate.Euclid
