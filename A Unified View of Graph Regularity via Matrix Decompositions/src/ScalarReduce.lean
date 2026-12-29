import ScalarEuclid
import RoundCopy
namespace GraphRegularity.Gate.Reduce
inductive State where
  | copyA (b : Tape) (u : Copy.State Bool)
  | copyB (a x : Tape) (u : Copy.State Bool)
  | gcd (a b : Tape) (u : Euclid.State)
  | top (b : Tape) (u : Divider.State)
  | wipe (b p r d : Tape)
  | bottom (p : Tape) (u : Divider.State)
  | clear (p q r d : Tape)
  | done (p q : Tape)
deriving Repr
def start (a b : Tape) := State.copyA b (.flip a [] [])
def step : State → Option State
  | .copyA b z =>
    match Copy.step z with
    | some t => some (.copyA b t)
    | none => match z with
      | .done a x => some (.copyB a x (.flip b [] []))
      | _ => none
  | .copyB a x z =>
    match Copy.step z with
    | some t => some (.copyB a x t)
    | none => match z with
      | .done b y => some (.gcd a b (Euclid.start x y))
      | _ => none
  | .gcd a b z =>
    match Euclid.step z with
    | some t => some (.gcd a b t)
    | none => match z with
      | .done d => some (.top b (.init a d [] []))
      | _ => none
  | .top b z =>
    match Divider.step z with
    | some t => some (.top b t)
    | none => match z with
      | .done p r d => some (.wipe b p r d)
      | _ => none
  | .bottom p z =>
    match Divider.step z with
    | some t => some (.bottom p t)
    | none => match z with
      | .done q r d => some (.clear p q r d)
      | _ => none
  | .wipe b p (_::r) d => some (.wipe b p r d)
  | .wipe b p [] d => some (.bottom p (.init b d [] []))
  | .clear p q (_::r) (_::d) => some (.clear p q r d)
  | .clear p q [] [] => some (.done p q)
  | _ => none

theorem wipeT (b p r d : Tape) : Trace step (r.length+1) (.wipe b p r d)
    (.bottom p (.init b d [] [])) := by
  induction r with
  | nil => exact .cons rfl (.refl _)
  | cons _ _ ih => exact .cons rfl ih
theorem clearT (p q r d : Tape) (h : r.length = d.length) :
    Trace step (r.length+1) (.clear p q r d) (.done p q) := by
  induction r generalizing d with
  | nil => cases d <;> simp at h; exact .cons rfl (.refl _)
  | cons _ _ ih => cases d <;> simp at h; exact .cons rfl (ih _ h)

def last (w : ℕ) := Divider.budget w + (w+1+(Divider.budget w + (w+1+1))+1)
def time (w : ℕ) := Copy.time w + (Copy.time w + ((2*w+1)*Euclid.pass w + (last w+1)+1)+1)

theorem divide (a b d : Tape) (ha : a.length = b.length) (hd : d.length = b.length)
    (pos : 0 < val d) :
    ∃ p q : Tape, p.length = b.length ∧ q.length = b.length ∧
      val p = val a / val d ∧ val q = val b / val d ∧
      Trace step (last b.length) (.top b (.init a d [] [])) (.done p q) := by
  obtain ⟨p,r,hp,hr,v,_,t⟩ := Divider.division a d (ha.trans hd.symm) pos
  obtain ⟨q,s,hq,hs,u,_,z⟩ := Divider.division b d hd.symm pos
  have i := t.lift (g := step) (.top b) (by intro x y h; simp only [step,h])
  have j := wipeT b p r d
  have k := z.lift (g := step) (.bottom p) (by intro x y h; simp only [step,h])
  have l := clearT p q s d hs
  rw [hr] at j
  rw [hs] at l
  rw [← hd] -- width only
  exact ⟨p,q,hp,hq,v,u,i.trans (.cons rfl (j.trans (k.trans (.cons rfl l))))⟩

theorem run (a b : Tape) (ha : a.length = b.length) (pos : 0 < val b) :
    let g := (val a).gcd (val b)
    ∃ p q : Tape, p.length = b.length ∧ q.length = b.length ∧
      val p = val a / g ∧ val q = val b / g ∧
      Within step (time b.length) (start a b) (.done p q) := by
  intro g
  obtain ⟨d,hd,v,t⟩ := Euclid.run a b ha b.length (Mag.magnitude b)
  obtain ⟨p,q,hp,hq,x,y,s⟩ := divide a b d ha hd (by rw [v]; exact Nat.gcd_pos_of_pos_right _ pos)
  rw [v] at x y
  have i := (Copy.clone a).lift (g := step) (.copyA b) (by intro u z e; simp only [step,e])
  have j := (Copy.clone b).lift (g := step) (.copyB a a) (by intro u z e; simp only [step,e])
  have k := t.lift (g := step) (.gcd a b) (by intro u z e; simp only [step,e])
  rw [ha] at i
  exact ⟨p,q,hp,hq,x,y,(Within.exactT i).trans (.cons rfl ((Within.exactT j).trans
    (.cons rfl (k.trans (.cons rfl (.exactT s))))))⟩
end GraphRegularity.Gate.Reduce
