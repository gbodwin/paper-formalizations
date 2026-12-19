import DirectedFlowCutGap.CompactFreshGuarantee

/-! Demand-driven sampling by retrying the deterministic solver on
successive prefixes. Stop before requesting another bit as soon as a
frame appears. The binary cap protects malformed inputs as well. -/
namespace DirectedFlowCutGap.CompactPrefixLoop
open BinaryArithmetic (Bits value isZero isZero_spec predecessor predecessor_spec)
open CompactFreshBits (Report)
open PhysicalCoverAccess (Read)
open CompactTapeRequest (request)

abbrev Probe := Bits → Read Bits

def extend (b : Bool) : Bits → Bits × ℕ
  | [] => ([b],3)
  | a::xs => let r := extend b xs; (a::r.1,r.2+4)

theorem extend_spec (b : Bool) (t : Bits) :
    (extend b t).1 = t ++ [b] ∧ (extend b t).2 = 4*t.length+3 := by
  induction t with
  | nil => exact ⟨rfl,rfl⟩
  | cons a xs ih =>
    rw [extend]
    exact ⟨congrArg (List.cons a) ih.1,by simp only [ih.2,List.length_cons]; omega⟩

def loop {M : Type → Type} [Monad M] (bit : M Bool) (probe : Probe)
    (fuel seen : Bits) (spent : ℕ) : M Report :=
  let z := probe seen
  match z.1 with
  | some frame => pure ⟨seen,some frame,spent+z.2+4⟩
  | none =>
    let empty := isZero fuel
    if zero : empty.1 = true then
      pure ⟨seen,none,spent+z.2+empty.2+8⟩
    else do
      let p := predecessor fuel
      let b ← bit
      let next := extend b seen
      loop bit probe p.1 next.1 (spent+z.2+empty.2+p.2+next.2+16)
termination_by value fuel
decreasing_by
  have pos := Nat.pos_of_ne_zero (fun eq => zero ((isZero_spec fuel).1.mpr eq))
  rw [(predecessor_spec fuel).1]
  omega

def run {M : Type → Type} [Monad M] (bit : M Bool) (probe : Probe) (s k : Bits) : M Report :=
  let a := request s k
  loop bit probe a.1 [] (a.2+4)

def vertex {M : Type → Type} [Monad M] (bit : M Bool) (s k : Bits) :=
  run bit (CompactBinarySolver.vertex s k) s k

def edge {M : Type → Type} [Monad M] (bit : M Bool) (s k : Bits) :=
  run bit (CompactBinarySolver.edge s k) s k

end DirectedFlowCutGap.CompactPrefixLoop
