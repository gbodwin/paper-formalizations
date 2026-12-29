import ReachabilityPreservers.Tracked

namespace ReachabilityPreservers.Run
variable {I A : Type*} [DecidableEq I]

structure Result (I A : Type*) where
  x : I → ℚ
  t : ℚ
  z : Trace A

def threshold (r : Row I A) := -r.b 0 / r.t

def endPoint (S : List (Row I A)) : Result I A :=
  match best threshold (S.filter (fun r => decide (0 < r.t))) with
  | none => ⟨0,-1,fun _ => 0⟩
  | some r => ⟨0,threshold r,fun f => r.t⁻¹*r.z f⟩

def descend : List I → List (Row I A) → Result I A
  | [],S => endPoint S
  | i::K,S =>
    let v := descend K (project i S)
    {v with x := move v.x i (restore i S v.t v.x)}

namespace Problem
variable (P : Problem I A)
def solve := descend P.keys P.start
def invariant (S : List (Row I A)) (v : Result I A) :=
  holds S v.t v.x ∧
    (v.t < 0 ∨ Lin P.labs v.z ∧ ∀ y, P.domOK y →
      v.t + v.z (fun a => P.row a y) ≤ P.cost y)

variable {P} {K : List I} {S : List (Row I A)}

theorem finish (p : P.Ready) (h : ∀ r ∈ S, P.Sound [] r) :
    P.invariant S (endPoint S) := by
  have con (r) (m : r ∈ S) (x) : r.b x = r.b 0 := (h r m).keys x 0 (by simp)
  have atZero (r) (m : r ∈ S) (e : r.t = 0) : 0 ≤ r.b 0 := by
    obtain ⟨y,l,k⟩ := p.yes
    have g := ((h r m).lin.nn k).trans ((h r m).bound y l)
    simpa only [e,zero_mul,add_zero,con r m y] using g
  unfold endPoint
  cases e : best threshold (S.filter (fun r => decide (0 < r.t))) with
  | none =>
    refine ⟨?_,Or.inl (by change (-1:ℚ) < 0;decide)⟩
    intro r m
    have n : r.t = 0 := le_antisymm (not_lt.mp (fun g => by
      have o : r ∈ S.filter (fun t => decide (0 < t.t)) := List.mem_filter.mpr
        ⟨m,decide_eq_true g⟩
      rw [empty e] at o;contradiction)) (h _ m).t
    simpa only [slack,n,zero_mul,zero_add] using atZero r m n
  | some r =>
    obtain ⟨u,v⟩ := maximum e
    obtain ⟨m,w⟩ := List.mem_filter.mp u
    have j := of_decide_eq_true w
    refine ⟨?_,Or.inr ⟨.scale _ (inv_nonneg.mpr j.le) (h r m).lin,?_⟩⟩
    · intro s k
      change 0 ≤ s.t*threshold r+s.b 0
      rcases (h s k).t.eq_or_lt with g|g
      · rw [← g,zero_mul,zero_add];exact atZero s k g.symm
      have l := v s (List.mem_filter.mpr ⟨k,decide_eq_true g⟩)
      have b := (div_le_iff₀ g).mp l
      linarith
    intro y l
    have u := (h r m).bound y l
    rw [con r m y] at u
    dsimp only [threshold]
    rw [← div_eq_inv_mul,← add_div,div_le_iff₀ j]
    linarith

theorem loop (p : P.Ready) (h : ∀ r ∈ S, P.Sound K r) :
    P.invariant S (descend K S) := by
  induction K generalizing S with
  | nil => exact finish p h
  | cons i K ih =>
    have v := ih (reduce h)
    rw [descend]
    exact ⟨lift (fun r m => (h r m).aff) v.1,v.2⟩

theorem solved (p : P.Ready) :
    P.feasible P.solve.x ∧ Lin P.labs P.solve.z ∧ P.solve.t = P.cost P.solve.x ∧
      ∀ y, P.domOK y → P.cost P.solve.x + P.solve.z (fun a => P.row a y) ≤ P.cost y := by
  have g : P.invariant P.start P.solve := loop p (initial p)
  obtain ⟨u,l⟩ := init_ok g.1
  obtain ⟨a,b⟩ := g.2.resolve_left (not_lt.mpr ((p.nn _ u.1).trans l))
  have k := b _ u.1
  have z := a.nn u.2
  exact ⟨u,a,by linarith,fun y m => by linarith only [l,b y m]⟩
end Problem
end ReachabilityPreservers.Run
