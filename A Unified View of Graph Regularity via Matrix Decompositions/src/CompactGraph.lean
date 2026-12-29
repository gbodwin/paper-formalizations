import CompactPair
namespace GraphRegularity.Gate.Compact.Graph
open Machine Addr Cost
variable {α : Type} {n b U : ℕ} {A : MatrixQ n} {C ε : ℚ} {q : OracleQ n}
inductive Entry (α : Type) where
  | depth (n w : ℕ) (h m : Store) (s : State)
  | wipe (n w k : ℕ) (h m t : Store)
  | run (t : Store) (s : PairState (Launch.State α))
  | active (a : Launch.State α)
def lift (t : Store) : PairState (Launch.State α) → Entry α
  | .run a => .active a
  | s => .run t s
def init (α : Type) (t : Store) (n : ℕ) (h m : Store) := Launch.beginWith α n h t m
def step (o : Weak.Port α) : Entry α → Option (Entry α)
  | .depth n w h m s =>
    match Compact.step s with
    | some u => some (.depth n w h m u)
    | none => match s with
      | .done k t => some (.wipe n w k h m t)
      | _ => none
  | .wipe n w (k+1) h m t => some (.wipe n w k h m t)
  | .wipe n w 0 h m t => some (.run t (pair (Launch.State α) n w h m))
  | .run t s => (next (init α t) (Launch.step o) s).map (lift t)
  | .active a => (Launch.step o a).map .active
theorem transfer (o : Weak.Port α) (t : Store) (a b : PairState (Launch.State α))
    (h : next (init α t) (Launch.step o) a = some b) :
    step o (lift t a) = some (lift t b) := by
  cases a with
  | run a =>
    simp only [next,Option.map_eq_some_iff] at h
    obtain ⟨x,u,rfl⟩ := h
    simp only [lift,step,u,Option.map_some]
  | _ => simp only [lift,step,h,Option.map_some]
theorem wipe (o : Weak.Port α) (n w k : ℕ) (h m t : Store) :
    Within (step o) (k+1) (.wipe n w k h m t) (.run t (pair (Launch.State α) n w h m)) := by
  induction k with
  | zero => exact .one rfl
  | succ _ ih => exact .cons rfl ih
def start (α : Type) (n w k : ℕ) (h m e : Store) :=
  Entry.depth (α:=α) n w h m (.next k e [])
def cost (n b U : ℕ) :=
  let k := Depth.width b
  time 2 k+(k+1+(charge n 7 (Calib.width n b)+Launch.budget n b U)+1)
theorem header (n : ℕ) (hc : Bits b (C:ℝ)) (he : Bits b (ε:ℝ)) :
    ∀ x ∈ Launch.fields n C ε, Fits (Calib.width n b) (rep x) := by
  intro x hx
  apply Calib.fits
  have a := Calib.larger n b
  have u := Calib.large n b
  simp only [Launch.fields,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [Rat.cast_zero];exact Bits.zero
  · exact WL.oneBit
  · exact hc.mono a
  · exact he.mono a
  · simpa using WL.natBit (show 4 ≤ Calib.bits n b by omega)
  · simpa using WL.natBit (show 2 ≤ Calib.bits n b by omega)
  · exact WL.natBit (Nat.le_add_left _ _)

end GraphRegularity.Gate.Compact.Graph
