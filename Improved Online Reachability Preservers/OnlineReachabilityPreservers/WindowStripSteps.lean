import OnlineReachabilityPreservers.WindowStripIncidence

/-! An occurrence on a supporting row is represented by its side
and its coordinate. The comparison order is decreasing in rank. -/
set_option autoImplicit false
noncomputable section
namespace OnlineReachabilityPreservers.WindowStrip.Layout
open scoped Classical
variable {N d : ℕ} [NeZero d] [Nontrivial (ZMod d)]

def rank (s : Bool) (u : Fin d) : ℤ := if s then rankRight u else rankLeft u

def part (j : Edge N) (b : Bool) (x : Vtx N d) : ℤ :=
  if decide (j.val < x.1.val) = b then rank b (entry j b (rep x)) else 0

def value (j : Edge N) (x : Vtx N d) := part j false x + part j true x

theorem part_side (j : Edge N) (b s : Bool) (g : Copy N d) :
    part j b (mark (side j s) g) = if s = b then rank s (entry j s g) else 0 := by
  have e : decide (j.val < (side j s).val) = s := by cases s <;> simp [side]
  unfold part
  change (if decide (j.val < (side j s).val) = b then _ else _) = _
  rw [e]
  split
  · subst b
    rw [extract]
  rfl

theorem value_mark (j : Edge N) (s : Bool) (g : Copy N d) :
    value j (mark (side j s) g) = rank s (entry j s g) := by
  cases s <;> simp [value,part_side]

theorem value_endpoint (e : Support N d) (s : Bool) (u : Fin d) :
    value e.1 (endpoint e s u) = rank s u := by
  rw [endpoint,value_mark,via_entry]

inductive Step : Row N d → Vtx N d → Vtx N d → Prop
  | main (g : Copy N d) (i j : Fin (N+1)) (lt : i < j) :
      Step (.inl g) (mark (spine i) g) (mark (spine j) g)
  | aux (e : Support N d) (s t : Bool) (g h : Copy N d)
      (l : line e.1 g = e) (r : line e.1 h = e)
      (lt : value e.1 (mark (side e.1 t) h) < value e.1 (mark (side e.1 s) g)) :
      Step (.inr e) (mark (side e.1 s) g) (mark (side e.1 t) h)

def signRank (s : Bool) (u : Fin d) := if s then rankRight u else -rankLeft u

def weight (e : Support N d) (b : Bool) (g : Copy N d) :=
  if line e.1 g = e then signRank b (entry e.1 b g) else 0

def boundary (j : Edge N) (b : Bool) := if b then (arm j).hi else (arm j).lo

theorem weight_shift (e : Support N d) (b : Bool) (a : ZMod d) (g : Copy N d) :
    weight e b (shift 64 (boundary e.1 b) a * g) = weight e b g := by
  obtain ⟨j,y⟩ := e
  cases b <;> simp [weight,entry,boundary,coord,line,axis_move,arm_ne j,(arm_ne j).symm]

def cutAt (e : Support N d) (b : Bool) : Cut (Dim N) 64 d :=
  ⟨boundary e.1 b,weight e b,weight_shift e b⟩

def crosses (j : Edge N) (x y : Vtx N d) :=
  x.1.val ≤ j.val ∧ j.val < y.1.val

def fee (e : Support N d) (b : Bool) : Row N d → Vtx N d → Vtx N d → ℤ
  | .inl g,x,y => if crosses e.1 x y then weight e b g else 0
  | .inr a,x,y => if a = e then part e.1 b y - part e.1 b x else 0

def gain (j : Edge N) (g : Copy N d) := gap (entry j false g) (entry j true g)

def costAt (e : Support N d) : Row N d → Vtx N d → Vtx N d → ℤ
  | .inl g,x,y => if crosses e.1 x y ∧ line e.1 g = e then gain e.1 g else 0
  | .inr a,x,y => if a = e then value e.1 y - value e.1 x else 0

theorem split_cost (e : Support N d) (i : Row N d) (x y : Vtx N d) :
    costAt e i x y = fee e false i x y + fee e true i x y := by
  cases i with
  | inl g =>
    by_cases c : crosses e.1 x y <;> by_cases a : line e.1 g = e <;>
      simp [costAt,fee,c,weight,a,signRank,gain,gap]
    omega
  | inr a =>
    simp only [costAt,fee,value]
    split <;> omega

end OnlineReachabilityPreservers.WindowStrip.Layout
