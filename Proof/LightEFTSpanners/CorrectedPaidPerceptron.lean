import LightEFTSpanners.CorrectedIntegerGrowth

/-! Scalar slots for the solver. Store the current sum after each
violation. Its equality to the original trail-based iterate is part
of the induction invariant. -/
namespace LightEFTSpanners.StrictLP.Meter
open Pack Finset
variable {I J : Type} [Fintype I] [Fintype J] [LinearOrder J] [DecidableEq I]

def scan (d r l : ℕ) := 16+(r+1)*(16+8*(d+1))+8*(l+1)
def trailSlots (d r l N : ℕ) := 1+N*scan d r l
def violations (w : J → I → ℤ) (y : I → ℤ) : Finset J :=
  univ.filter fun j => w j ⬝ᵥ y ≤ 0

abbrev State (I J : Type) := List J × Memo I ℤ × ℕ

def advance (is : List I) (w : J → I → ℤ) (s : State I J) : State I J :=
  let y := read s.2.1
  let cost := s.2.2 + scan (Fintype.card I) (Fintype.card J) is.length
  if h : (violations w y).Nonempty then
    let j := (violations w y).min' h
    (j :: s.1, freeze is (w j + y),cost)
  else (s.1,s.2.1,cost)

def search (is : List I) (w : J → I → ℤ) : ℕ → State I J :=
  Nat.rec ([],freeze [] 0,1) (fun _ => advance is w)

theorem advance_spec (is : List I) (w : J → I → ℤ) (s : State I J)
    (hs : read s.2.1 = position w s.1) :
    (advance is w s).1 = extend w s.1 ∧
    read (advance is w s).2.1 = position w (extend w s.1) ∧
    (advance is w s).2.2 = s.2.2 + scan (Fintype.card I) (Fintype.card J) is.length := by
  simp only [advance,hs,extend,violations,bad]
  by_cases h : (bad w s.1).Nonempty <;> unfold bad at h <;>
    simp [h,position_cons,hs,read_freeze]

theorem search_spec (is : List I) (w : J → I → ℤ) (N : ℕ) :
    (search is w N).1 = trail w N ∧
    read (search is w N).2.1 = position w (trail w N) ∧
    (search is w N).2.2 = trailSlots (Fintype.card I) (Fintype.card J) is.length N := by
  induction N with
  | zero => simp [search,trail,position,read_freeze,trailSlots]
  | succ n ih =>
    have h := advance_spec is w (search is w n) (by rw [ih.1,ih.2.1])
    rw [ih.1,ih.2.2,trailSlots] at h
    rw [trailSlots,Nat.succ_mul,← add_assoc 1]
    exact h

/-- Reserve complete source scans for the normalization product and
row maxima even if several entries share the result. -/
def prepare (d r l m : ℕ) := 16+(m+1)*(l+1)*(16+(r+1)*(12+8*(d+1)))
def direct (d r l N : ℕ) := 16+(r+1)*(16+8*(N+1))+(l+1)*(16+(r+1)*(12+8*(d+1)))
def stepSlots (d r l m M : ℕ) :=
  let N := (M*r)^2
  prepare d r l m + trailSlots d r l N + scan d r l + direct d r l N

variable [Nonempty J]

def step (is : List I) (js : List J) (a : J → I → ℤ) (M : ℕ) : Option (I → ℤ) × ℕ :=
  let d := Fintype.card I
  let r := Fintype.card J
  let w := cacheRows is js (scaled a)
  let s := search is w (rounds J M)
  let cost := prepare d r is.length js.length + s.2.2 + scan d r is.length
  if (violations w (read s.2.1)).Nonempty then
    (some (read (freeze is (grid M (unitSize a) (w (common s.1))))),
      cost + direct d r is.length s.1.length)
  else (none,cost)

theorem step_spec (is : List I) (js : List J) (a : J → I → ℤ) (M : ℕ) :
    (step is js a M).1 = solveStep a M ∧
    (step is js a M).2 ≤ stepSlots (Fintype.card I) (Fintype.card J) is.length js.length M := by
  obtain ⟨he,hp,hc⟩ := search_spec is (scaled a) (rounds J M)
  have hl := length_le (scaled a) (rounds J M)
  simp only [step,cacheRows_eq,he,hp,hc,read_freeze,solveStep,stepSlots,violations,bad]
  by_cases h : (bad (scaled a) (trail (scaled a) (rounds J M))).Nonempty
  · unfold bad at h
    simp only [h,ite_true]
    refine ⟨trivial,Nat.add_le_add_left ?_ _⟩
    unfold direct
    unfold rounds at *
    gcongr
  · unfold bad at h
    simp only [h,ite_false]
    exact ⟨trivial,Nat.le_add_right _ _⟩

end LightEFTSpanners.StrictLP.Meter
