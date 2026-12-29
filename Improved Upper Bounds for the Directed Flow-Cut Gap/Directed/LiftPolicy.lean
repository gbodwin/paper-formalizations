import Directed.LiftService
namespace Directed.Potential
open Online Fair Maker Height Adaptive Finset Witness
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    (S : Solver) (lock : Bool) (U : Finset V) (a b : V) (B : ℚ) (u : V → ℚ)

def offer : Option (V → ℚ) :=
  if Emit.needs G U a b B && Emit.primal G U a b (Maker.seed U u) B then
    (service G U a b B S).map (fun v => restore U (Poly.readX (Emit.parse (Emit.index V) v.2)))
  else none

def choose : V → ℚ :=
  match offer G S U a b B u with
  | none => quick G U B u a b
  | some x =>
    if lock && decide (∃ j, x j ≠ quick G U B u a b j) then quick G U B u a b else x

def Compatible : Prop :=
  ∀ U a b B u x, offer G S U a b B u = some x → x = quick G U B u a b

theorem choose_eq (t : lock = true ∨ Compatible G S) :
    choose G S lock U a b B u = quick G U B u a b := by
  unfold choose
  split
  · rfl
  next x h =>
    split
    · rfl
    next z =>
      rcases t with t|t
      · funext j
        by_contra ne
        apply z
        rw [Bool.and_eq_true,decide_eq_true_eq]
        exact ⟨t,j,ne⟩
      exact t U a b B u _ h

theorem offer_opt {x} (e : offer G S U a b B u = some x) (hb : 0 ≤ B) :
    Original G U a b (B:ℝ) (lift x) ∧
    ∀ y, Original G U a b (B:ℝ) y → ∑ i ∈ U, lift x i ≤ ∑ i ∈ U, y i := by
  unfold offer at e
  split at e
  · obtain ⟨v,h,rfl⟩ := Option.map_eq_some_iff.mp e
    exact (service_paper G U a b B S h hb).2
  contradiction

def prepare (cmp : ℚ → ℚ → Bool) (P : Finset (Pair V)) (U : Finset V)
    (w : Family V) (B : ℚ) :=
  let z := cache P (fun j => choose G S lock U j.1 j.2 B (w j))
  if cmp (weight P U w) (weight P U z) then (z,4*B) else (w,B)

theorem prepare_eq (t : lock = true ∨ Compatible G S) (cmp : ℚ → ℚ → Bool)
    (P : Finset (Pair V)) (w : Family V) :
    prepare G S lock cmp P U w B = Online.prepare G cmp P U w B := by
  simp only [prepare,choose_eq G S lock _ _ _ _ _ t,Online.prepare]
  rfl

def walk (cmp : ℚ → ℚ → Bool) :
    ℕ → Finset (Pair V) → Finset V → Family V → ℚ → Runner (Finset V)
  | 0,_,U,_,_ => done U
  | r+1,P,U,w,B =>
    if h : P.Nonempty then
      let e := prepare G S lock cmp P U w B
      tick 1 (Online.chain (sample (demand P h)) fun j =>
        let f := Program.metric G (e.1 j.val) j.val.1
        Online.chain (sample (sampler (e.1 j.val) f)) fun t =>
          walk cmp r (P.erase j.val) (U \ hit U (e.1 j.val) f t) e.1 e.2)
    else done U

theorem walk_eq (t : lock = true ∨ Compatible G S) (cmp : ℚ → ℚ → Bool)
    (r : ℕ) (P : Finset (Pair V)) (w : Family V) :
    walk G S lock cmp r P U w B = path G cmp (fun _ _ _ _ => 1) r P U w B := by
  induction r generalizing P U w B with
  | zero => rfl
  | succ r ih => simp only [walk,path,prepare_eq G S lock _ _ t,ih]

def policy (L : ℚ) (C : ℕ) : Runner (Finset V) :=
  let n := Fintype.card V
  let P := initial G L
  let f := walk G S lock (logarithmic n) P.card P univ (fun _ _ => 1/L) (1/L)
  Online.chain (repeatRuns f (rounds n*C)) fun xs => done (answer xs)

theorem policy_eq (t : lock = true ∨ Compatible G S) (L : ℚ) (C : ℕ) :
    policy G S lock L C = Online.run G L C := by
  simp only [policy,walk_eq G S lock _ _ t,Online.run,Online.policy,once]

theorem tapes (L : ℚ) (C : ℕ) (t : Tape) :
    (policy G S true L C t).2 = pull t (algorithm G L C) := by
  rw [policy_eq G S true (.inl rfl)]
  exact (run_spec G L C).same t
end Directed.Potential
