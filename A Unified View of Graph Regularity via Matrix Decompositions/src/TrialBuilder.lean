import TrialUnary
namespace GraphRegularity.Gate.Trial.Unary
open Machine Addr
abbrev Params := ℕ × ℕ × ℕ
structure Plan where
  value : Params → ℕ
  run : Box Params (Params × ℕ)
  ticks : Params → ℕ
  proof : ∀ a, run.Runs (ticks a) a (a,value a)
def dim : Plan where
  value a := a.1
  run := double.route (fun (n,k,j) => (n,(k,j))) (fun (n,t) (k,j) => ((n,k,j),t))
  ticks a := addCost a.1
  proof := by
    rintro ⟨n,k,j⟩
    apply Box.wiring _ _ _ (k,j) (doubleT n) <;> rfl
def bound : Plan where
  value a := a.2.1
  run := double.route (fun (n,k,j) => (k,(n,j))) (fun (k,t) (n,j) => ((n,k,j),t))
  ticks a := addCost a.2.1
  proof := by
    rintro ⟨n,k,j⟩
    apply Box.wiring _ _ _ (n,j) (doubleT k) <;> rfl
def factor : Plan where
  value a := a.2.2
  run := double.route (fun (n,k,j) => (j,(n,k))) (fun (j,t) (n,k) => ((n,k,j),t))
  ticks a := addCost a.2.2
  proof := by
    rintro ⟨n,k,j⟩
    apply Box.wiring _ _ _ (n,k) (doubleT j) <;> rfl
def small (f : Bool) : Plan where
  value _ := if f then 1 else 0
  run := ⟨Params,id,fun _ => none,fun a => some (a,if f then 1 else 0)⟩
  ticks _ := 0
  proof := fun _ => ⟨_,.exactT (.refl _),rfl,rfl⟩
def combine (p : Bool) (f g : Plan) : Plan where
  value a := answer p (f.value a) (g.value a)
  run := f.run ▷▷ g.run.carry ℕ ▷▷ (op p).route
    (fun ((a,y),x) => ((x,y),a)) (fun z a => (a,z))
  ticks a := Box.join (f.ticks a) (Box.join (g.ticks a) (opCost p (f.value a) (g.value a)))
  proof := by
    intro a
    refine (f.proof a).seqT (((g.proof a).keep (f.value a)).seqT ?_)
    apply Box.wiring _ _ _ a (opT p (f.value a) (g.value a)) <;> rfl
instance : Add Plan := ⟨combine false⟩
instance : Mul Plan := ⟨combine true⟩
def literal : ℕ → Plan
  | 0 => small false
  | c+1 => literal c + small true
instance (n : ℕ) : OfNat Plan n := ⟨literal n⟩
theorem addValue (x y : Plan) (a : Params) : (x+y).value a=x.value a+y.value a := rfl
theorem mulValue (x y : Plan) (a : Params) : (x*y).value a=x.value a*y.value a := rfl
theorem numValue (n : ℕ) (a : Params) : (literal n).value a=n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [literal,addValue,ih];rfl
end GraphRegularity.Gate.Trial.Unary
