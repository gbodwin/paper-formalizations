import RoundCopy
import GateCompare
namespace GraphRegularity.Gate.Minimum
inductive State where
  | newScore (old : Store) (c : Copy.State Symbol)
  | oldScore (news : Store) (c : Copy.State Symbol)
  | compare (old news : Store) (d : Device)
  | clear (pair lose keep : Store) (swap : Bool)
  | done (score : Store) (swap : Bool)
deriving Repr
def step (first : Bool) : State → Option State
  | .newScore old c =>
    match Copy.step c with
    | some u => some (.newScore old u)
    | none => match c with
      | .done n t => some (.oldScore n (.flip old [] t))
      | _ => none
  | .oldScore n c =>
    match Copy.step c with
    | some u => some (.oldScore n u)
    | none => match c with
      | .done old t => some (.compare old n (Gate.start t 0 1))
      | _ => none
  | .compare old n d =>
    match Gate.step d with
    | some u => some (.compare old n u)
    | none => match d with
      | .done t le => some (if first || !le then .clear t old n true else .clear t n old false)
      | _ => none
  | .clear (_::t) a b s => some (.clear t a b s)
  | .clear [] (_::a) b s => some (.clear [] a b s)
  | .clear [] [] b s => some (.done b s)
  | _ => none

theorem clearT (f : Bool) (p a b : Store) (s : Bool) :
    Trace (step f) (p.length+a.length+1) (.clear p a b s) (.done b s) := by
  induction p with
  | nil =>
    rw [List.length_nil,zero_add]
    induction a with
    | nil => exact .cons rfl (.refl _)
    | cons _ _ ih => exact .cons rfl ih
  | cons _ _ ih => rw [List.length_cons,Nat.succ_add]; exact .cons rfl ih

def time (w : ℕ) :=
  Copy.time (w+1) + (Copy.time (w+1) + (elapsed w 0 1 + ((2*(w+1)+(w+1)+1)+1)+1)+1)
def beginMin (old news : Store) := State.newScore old (.flip news [] [])
@[simp] theorem recLen (w : ℕ) (q : ℚ) : (record w q).length = w+1 := by simp [record]
theorem choose (f : Bool) (w : ℕ) (x y : ℚ)
    (hx : Machine.Fits w (Machine.rep x)) (hy : Machine.Fits w (Machine.rep y)) :
    let swap := f || !decide (x ≤ y)
    Trace (step f) (time w) (beginMin (record w x) (record w y))
      (.done (if swap then record w y else record w x) swap) := by
  intro swap
  let p := record w x
  let q := record w y
  have a := (Copy.clone q).lift (g := step f) (.newScore p)
    (by intro i j e; simp only [step,e])
  have b := (Copy.both p q).lift (g := step f) (.oldScore q)
    (by intro i j e; simp only [step,e])
  have c := (compareTable w [x,y] 0 1 (by simp) (by simp) hx hy).lift (g := step f)
    (.compare p q) (by intro i j e; simp only [step,e])
  have tab : table w [x,y] = p ++ q := by simp [table,p,q]
  rw [tab] at c
  have lenp : p.length = w+1 := recLen _ _
  have lenq : q.length = w+1 := recLen _ _
  rw [lenq] at a
  rw [lenp] at b
  have d : Trace (step f) (2*(w+1)+(w+1)+1+1)
      (.compare p q (.done (p ++ q) (decide (x ≤ y))))
      (.done (if swap then q else p) swap) := by
    cases h : swap with
    | false =>
      have t := clearT f (p ++ q) q p false
      rw [List.length_append,lenp,lenq,← two_mul] at t
      unfold swap at h
      exact .cons (by simp only [step,Gate.step,h]; rfl) t
    | true =>
      have t := clearT f (p ++ q) p q true
      rw [List.length_append,lenp,lenq,← two_mul] at t
      unfold swap at h
      exact .cons (by simp only [step,Gate.step,h]; rfl) t
  exact a.trans (.cons rfl (b.trans (.cons rfl (c.trans d))))
end GraphRegularity.Gate.Minimum
