import TreeMemory
import CompactTable
namespace GraphRegularity.Gate.Balanced.Launch
open Machine Addr Cost
inductive State where
  | input (n r : ℕ) (d : Rows) (g : Tape) (s : Compact.State)
  | drain (n r k : ℕ) (d : Rows) (g : Tape) (h : Store)
  | write (r : ℕ) (d : Rows) (g : Tape) (s : S)
  | wipe (n r : ℕ) (d : Rows) (g : Tape) (h a : Store)
  | run (s : Route.State)
def step (m b : Bool) : State → Option State
  | .input n r d g s =>
    match Compact.step s with
    | some t => some (.input n r d g t)
    | none => match s with
      | .done k a => some (.drain n r k d g a)
      | _ => none
  | .drain n r (k+1) d g h => some (.drain n r k d g h)
  | .drain n r 0 d g h => some (.write r d g (Buffer.beginWith n h))
  | .write r d g s =>
    match Addr.step s with
    | some t => some (.write r d g t)
    | none => match s with
      | .go [] a ⟨h,[],y⟩ [] => some (.wipe (a .size) r d g h y)
      | _ => none
  | .wipe n r d g (_::h) y => some (.wipe n r d g h y)
  | .wipe n r d g [] y => some (.run (Route.beginWith n r y d g))
  | .run s => (Route.step m b s).map .run
theorem drain (m b : Bool) (n r k : ℕ) (d : Rows) (g : Tape) (h : Store) :
    Within (step m b) (k+1) (.drain n r k d g h) (.write r d g (Buffer.beginWith n h)) := by
  induction k with
  | zero => exact .one rfl
  | succ _ ih => exact .cons rfl ih
theorem wipe (m b : Bool) (n r : ℕ) (d : Rows) (g : Tape) (h a : Store) :
    Within (step m b) (h.length+1) (.wipe n r d g h a) (.run (Route.beginWith n r a d g)) := by
  induction h with
  | nil => exact .one rfl
  | cons _ _ ih => exact .cons rfl ih
variable {n r B D : ℕ} {w : DistQ n}
theorem fit (h : Key.Input B D w) : ∀ x ∈ Buffer.data D w, Fits (Key.width n B) (rep x) := by
  intro x hx
  have g : Bits B (x:ℝ) := by
    simp only [Buffer.data,List.mem_cons,Addr.row,List.mem_map] at hx
    rcases hx with rfl|rfl|rfl|⟨i,_,rfl⟩
    · rw [Rat.cast_zero];exact Bits.zero
    · exact WL.oneBit
    · exact WL.natBit h.hd
    · exact h.hw _
  exact fits_bits (g.mono (Nat.le_add_left _ _))
def beginWith (n r W : ℕ) (a : Store) (d : Rows) (g : Tape) :=
  State.input n r d g (.next W a [])
def setup (n W : ℕ) := Compact.time (n+3) W+
  (W+1+(Buffer.time n W+((n+3)*(W+1)+1+1))+1)
theorem prepare (m b : Bool) (r : ℕ) (d : Rows) (g : Tape) (h : Key.Input B D w) :
    let W := Key.width n B
    Within (step m b) (setup n W) (beginWith n r W (Compact.pack (Buffer.data D w)) d g)
      (.run (Route.beginWith n r (Key.mem B w D) d g)) := by
  intro W
  have a := (Compact.execute _ (fit h)).lift (g:=step m b) (.input n r d g)
    (by intro i t e;simp only [step,e])
  have u := drain m b n r W d g (Buffer.buf W D w)
  have v := (Buffer.write h).lift (g:=step m b) (.write r d g) (by intro i t e;simp only [step,e])
  have z := wipe m b n r d g (Buffer.buf W D w) (Key.mem B w D)
  have e : (Buffer.data D w).length = n+3 := by simp [Buffer.data,Addr.row]
  rw [e] at a
  rw [Buffer.buf,table_length,e] at z
  exact a.trans (.cons rfl (u.trans (v.trans (.cons rfl z))))
end GraphRegularity.Gate.Balanced.Launch
