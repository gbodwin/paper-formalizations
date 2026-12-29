import LocalError.LongestFirst

/-! Rational longest-first scans. These definitions take no real-valued
comparison oracle. An item keeps its key, its original cost and its path position. -/
namespace LocalError.Scan
variable {I : Type}

structure Row (I : Type) where
  key : I
  cost : ℚ
  pos : ℚ
deriving Repr

def keys (l : List (Row I)) := l.map Row.key

def layout (w : I → ℚ) (keep : I → Bool) : ℚ → List I → List (Row I)
  | _, [] => []
  | a, e :: l =>
    let b := w e
    let q := layout w keep (a+b) l
    if keep e then ⟨e,b,a⟩ :: q else q

theorem layout_keys (w : I → ℚ) (keep : I → Bool) (a : ℚ) (l : List I) :
    keys (layout w keep a l) = l.filter keep := by
  induction l generalizing a with
  | nil => rfl
  | cons e l ih =>
    unfold keys at *
    cases h : keep e <;> simp [layout,h,ih]

/-- The first occurrence wins every tie. The second return field counts comparisons. -/
def pick (x : Row I) : List (Row I) → Row I × ℕ
  | [] => (x,0)
  | y::l =>
    let z := if x.cost < y.cost then y else x
    let out := pick z l
    (out.1,out.2+1)

theorem pick_spec (x : Row I) (l : List (Row I)) :
    (pick x l).1 ∈ x::l ∧ (∀ y ∈ x::l, y.cost ≤ (pick x l).1.cost) ∧
      (pick x l).2 = l.length := by
  induction l generalizing x with
  | nil => simp [pick]
  | cons y l ih =>
    let z := if x.cost < y.cost then y else x
    obtain ⟨hm,hb,hc⟩ := ih z
    have hz : z ∈ x::y::l ∧ x.cost ≤ z.cost ∧ y.cost ≤ z.cost := by
      unfold z
      split <;> simp_all only [List.mem_cons] <;> grind
    have he := hb z (List.mem_cons_self ..)
    refine ⟨?_,?_,by simp only [pick,List.length_cons]; exact congrArg Nat.succ hc⟩
    · change (pick z l).1 ∈ x::y::l
      exact (List.mem_cons.mp hm).elim (fun eq => eq.symm ▸ hz.1)
        (fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
    · intro r hr
      rcases List.mem_cons.mp hr with rfl|hr
      · exact hz.2.1.trans he
      rcases List.mem_cons.mp hr with rfl|hr
      · exact hz.2.2.trans he
      exact hb r (List.mem_cons_of_mem _ hr)

/-- Each call on a row subtracts positions, takes absolute value, and
compares against the same inclusive deletion radius. -/
def screen (a r : ℚ) : List (Row I) → List (Row I) × ℕ
  | [] => ([],0)
  | x::l =>
    let out := screen a r l
    (if r < |x.pos-a| then x::out.1 else out.1, out.2+1)

theorem screen_spec (a r : ℚ) (l : List (Row I)) :
    (screen a r l).1 = l.filter (fun x => decide (r < |x.pos-a|)) ∧
    (screen a r l).2 = l.length := by
  induction l with
  | nil => simp [screen]
  | cons x l ih => simp [screen,ih.1,ih.2,List.filter_cons]

structure Selection (I : Type) where
  chosen : List I
  maxima : ℕ
  distances : ℕ
deriving Repr

def loop (α : ℚ) : ℕ → List (Row I) → Selection I
  | 0, _ | _, [] => ⟨[],0,0⟩
  | fuel+1, x::l =>
    let best := pick x l
    let active := screen best.1.pos (2*α*best.1.cost) (x::l)
    let out := loop α fuel active.1
    ⟨best.1.key :: out.chosen,best.2 + out.maxima,active.2 + out.distances⟩

def run (w : I → ℚ) (keep : I → Bool) (α : ℚ) (es : List I) : Selection I :=
  loop α es.length (layout w keep 0 es)

/-- Unit charges for reading cost, updating the coordinate, testing the
missing flag, comparing candidates, threshold multiplication, subtraction,
absolute value and radius comparison. List and bit-level costs are excluded. -/
def charge (es : List I) (out : Selection I) :=
  3*es.length + out.maxima + 2*out.chosen.length + 3*out.distances

end LocalError.Scan
