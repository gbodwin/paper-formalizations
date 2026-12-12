import LightEFTSpanners.CorrectedIntegerGrowth

/-! Scalar instruction slots for the integer solver. Linear table
reads are priced separately per slot. A violation scan allows each
dot-product term to reconstruct a coordinate from the whole trail. -/
namespace LightEFTSpanners.StrictLP.Meter
open Pack
variable {I J : Type} [Fintype I] [Fintype J] [LinearOrder J]

def scan (d r t : ℕ) := 8+(r+1)*(16+(d+1)*(16+8*(t+1)))
def trailSlots (d r N : ℕ) := 1+N*scan d r N
def search (w : J → I → ℤ) : ℕ → List J × ℕ :=
  Nat.rec ([],1) (fun _ s =>
    (extend w s.1,s.2 + scan (Fintype.card I) (Fintype.card J) s.1.length))

theorem search_spec (w : J → I → ℤ) (N : ℕ) :
    (search w N).1 = trail w N ∧
    (search w N).2 ≤ trailSlots (Fintype.card I) (Fintype.card J) N := by
  induction N with
  | zero => exact ⟨rfl,by simp [search,trailSlots]⟩
  | succ n ih =>
    let d := Fintype.card I
    let r := Fintype.card J
    change extend w (search w n).1 = extend w (trail w n) ∧
      (search w n).2 + scan d r (search w n).1.length ≤ _
    rw [ih.1]
    refine ⟨rfl,(Nat.add_le_add_right ih.2 _).trans ?_⟩
    rw [trailSlots,trailSlots,Nat.succ_mul,← add_assoc]
    have hh := length_le w n
    unfold scan
    dsimp only [d,r]
    gcongr <;> omega

/-- Reserve the complete source scans for the normalization product
and the row maximum even if several entries share the result. -/
def prepare (d r l m : ℕ) := 16+(m+1)*(l+1)*(16+(r+1)*(12+8*(d+1)))
def direct (d r l N : ℕ) := 16+(r+1)*(16+8*(N+1))+(l+1)*(16+(r+1)*(12+8*(d+1)))
def stepSlots (d r l m M : ℕ) :=
  let N := (M*r)^2
  prepare d r l m + trailSlots d r N + scan d r N + direct d r l N

variable [Nonempty J] [DecidableEq I]

def step (is : List I) (js : List J) (a : J → I → ℤ) (M : ℕ) : Option (I → ℤ) × ℕ :=
  let d := Fintype.card I
  let r := Fintype.card J
  let w := cacheRows is js (scaled a)
  let s := search w (rounds J M)
  let cost := prepare d r is.length js.length + s.2 + scan d r s.1.length
  if (bad w s.1).Nonempty then
    (some (read (freeze is (grid M (unitSize a) (w (common s.1))))),
      cost + direct d r is.length s.1.length)
  else (none,cost)

theorem step_spec (is : List I) (js : List J) (a : J → I → ℤ) (M : ℕ) :
    (step is js a M).1 = solveStep a M ∧
    (step is js a M).2 ≤ stepSlots (Fintype.card I) (Fintype.card J) is.length js.length M := by
  obtain ⟨he,hc⟩ := search_spec (scaled a) (rounds J M)
  have hl := length_le (scaled a) (rounds J M)
  simp only [step,cacheRows_eq,he,read_freeze,solveStep,stepSlots]
  have hs : scan (Fintype.card I) (Fintype.card J) (trail (scaled a) (rounds J M)).length ≤
      scan (Fintype.card I) (Fintype.card J) (rounds J M) := by unfold scan; gcongr
  simp only [rounds] at hc hl hs ⊢
  by_cases h : (bad (scaled a) (trail (scaled a) ((M*Fintype.card J)^2))).Nonempty <;>
    simp only [h,ite_true,ite_false]
  · refine ⟨trivial,?_⟩
    apply Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hc _) hs)
    unfold direct
    gcongr
  · exact ⟨trivial,(Nat.add_le_add (Nat.add_le_add_left hc _) hs).trans (Nat.le_add_right _ _)⟩

end LightEFTSpanners.StrictLP.Meter
