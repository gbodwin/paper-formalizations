import SymEndpoint
set_option synthInstance.maxSize 8192
open GraphRegularity GraphRegularity.Gate GraphRegularity.Machine GraphRegularity.Gate.Addr
open GraphRegularity.Gate.Trial GraphRegularity.Gate.LearnRun
namespace SymmetryChecks
def drive {α : Type} (f : α → Option α) : ℕ → α → α
  | 0,x => x
  | k+1,x => match f x with
    | none => x
    | some y => drive f k y
def check {A B : Type} [BEq B] (p : Box A B) (x : A) (y : B) : Bool :=
  let s := drive p.step 14000000 (p.start x)
  (p.step s).isNone && (p.out s == some y)
namespace S
open GraphRegularity.Gate.Trial.Symmetric
def smallA : MatrixQ 2 := fun p => if p.1 = p.2 then (if p.1 = 0 then 1 else 0) else 3
def trialD : Machine.Record 2 :=
  ⟨2,fun i => if i = 0 then 1 else 2,⟨0,fun i =>
    if i = 0 then (fun x => decide (x = 0),fun x => decide (x = 1)) else
      (fun _ => true,fun _ => true),fun i => if i = 0 then -1/3 else 2/5⟩⟩
def model : MatrixQ 2 := fun p => if p.1 = p.2 then 2/5 else 7/30
def residual : MatrixQ 2 := fun p => if p.1 = p.2 then (if p.1 = 0 then 3/5 else -8/5) else 38/15
def out : Saved :=
  let g := reply (trialD.t.mask (0 : Fin 2)) ++ reply (trialD.t.mask (1 : Fin 2))
  let u := reply ((trialD.t.mask (0 : Fin 2)).swap) ++ reply (trialD.t.mask (1 : Fin 2))
  let t := table 10 [-1/6,1/5]
  (2,2,header 10 2 8 24,table 10 [1,2],mcode 10 smallA,mcode 10 model,mcode 10 residual,g,t,u,t)
def decomp := check emit (win 10 8 24 smallA trialD) out
def stopped :=
  check idle (base 10 8 96 smallA) (win 10 8 96 smallA (empty 2)) &&
  check emit (win 10 8 96 smallA (empty 2))
    (0,2,header 10 2 8 96,table 10 [1,1],mcode 10 smallA,mcode 10 (0 : MatrixQ 2),
      mcode 10 smallA,[],[],[],[])
def guard (A : MatrixQ 2) (ε τ : ℚ) (l z : Bool) :=
  check Symmetric.test (initial 10 8 A 1 (3/2) ε) (l,z,base 10 8 τ A)
#eval (guard smallA (1/2) 24 true false,guard smallA 2 96 false false,
  guard 0 1 0 true true,guard smallA 1 48 true false,stopped,decomp)
end S
end SymmetryChecks
