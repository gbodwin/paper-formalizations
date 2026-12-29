import Domain

namespace Steal.Code.Readback
abbrev Name := List Nat
abbrev Form := Expr Name Name
abbrev Net := Circuit Name Name
abbrev Raw := List Name × Net × Net
abbrev Parser (α : Type) := List Nat → Option (α × List Nat)
variable {I J : Type}

def toForm (u : I → Name) (v : J → Name) : Expr I J → Form
| .lit b => .lit b
| .reg j => .reg (v j)
| .inp i => .inp (u i)
| .neg a => .neg (toForm u v a)
| .both a b => .both (toForm u v a) (toForm u v b)
| .either a b => .either (toForm u v a) (toForm u v b)
def toLayer (u : I → Name) (v : J → Name) (L : Layer I J) :=
  L.map fun x => (v x.1,toForm u v x.2)
def toNet (u : I → Name) (v : J → Name) (C : Circuit I J) : Net :=
  ⟨C.layers.map (toLayer u v),toForm u v C.out⟩

def name : Parser Name
| 0::r => some ([0],r)
| 1::r => some ([1],r)
| 2::a::b::c::r => some ([2,a,b,c],r)
| _ => none
def form : Nat → Parser Form
| 0, _ => none
| n+1, 0::r => do
    let (a,r) ← form n r
    let (b,r) ← form n r
    pure (.both a b,r)
| n+1, 1::r => do
    let (a,r) ← form n r
    let (b,r) ← form n r
    pure (.either a b,r)
| _+1, 2::b::r => some (.lit (b == 1),r)
| _+1, 3::a::b::c::d::r => some (.reg [a,b,c,d],r)
| _+1, 4::r => do
    let (i,r) ← name r
    pure (.inp i,r)
| n+1, 10::r => do
    let (a,r) ← form n r
    pure (.neg a,r)
| _+1, _ => none

def layer : Nat → Parser (Layer Name Name)
| 0, _ => none
| n+1, 5::a::b::c::d::r => do
    let (e,r) ← form n r
    let (L,r) ← layer n r
    pure (([a,b,c,d],e)::L,r)
| _+1, 7::r => some ([],r)
| _+1, _ => none

def net : Nat → Parser Net
| 0, _ => none
| n+1, 6::r => do
    let (L,r) ← layer n r
    let (C,r) ← net n r
    pure (⟨L::C.layers,C.out⟩,r)
| n+1, 9::r => do
    let (e,r) ← form n r
    pure (⟨[],e⟩,r)
| _+1, _ => none

def inputs : Nat → Parser (List Name)
| 0, _ => none
| n+1, 8::r => do
    let (i,r) ← name r
    let (xs,r) ← inputs n r
    pure (i::xs,r)
| _+1, r => some ([],r)

def decode (s : List Nat) : Option Raw := do
  let (xs,r) ← inputs s.length s
  let (C,r) ← net r.length r
  let (D,r) ← net r.length r
  if r.isEmpty then pure (xs,C,D) else none

variable (q : General.Query)
theorem parseName (i : q.I) (r : List Nat) : name (q.u i ++ r) = some (q.u i,r) := by
  rcases q.wire i with a|a|⟨a,b,c,h⟩ <;> simp [*,name]

theorem four (j : q.J) : ∃ a b c d, q.v j = [a,b,c,d] := by
  have h := q.reg j
  generalize q.v j = xs at *
  rcases xs with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|s⟩⟩⟩⟩ <;> simp_all

theorem parseForm (e : Expr q.I q.J) (r : List Nat) (n : Nat)
    (h : (encodeExpr q.u q.v e ++ r).length ≤ n) :
    form n (encodeExpr q.u q.v e ++ r) = some (toForm q.u q.v e,r) := by
  induction e generalizing n r with
  | lit b =>
    cases n with
    | zero => simp [encodeExpr] at h
    | succ n => cases b <;> rfl
  | reg j =>
    obtain ⟨a,b,c,d,g⟩ := four q j
    cases n with
    | zero => simp [encodeExpr] at h
    | succ n => simp [encodeExpr,g,form,toForm]
  | inp i =>
    cases n with
    | zero => simp [encodeExpr] at h
    | succ n => simp [encodeExpr,form,parseName,toForm]
  | neg e ih =>
    cases n with
    | zero => simp [encodeExpr] at h
    | succ n =>
      rw [encodeExpr,List.cons_append,List.length_cons] at h
      simp [encodeExpr,form,ih _ _ (Nat.le_of_succ_le_succ h),toForm]
  | both a b ia ib | either a b ia ib =>
    cases n with
    | zero => simp [encodeExpr] at h
    | succ n =>
      simp only [encodeExpr,List.cons_append,List.length_cons,List.length_append] at h
      have x := ia (encodeExpr q.u q.v b ++ r) n (by simp only [List.length_append]; omega)
      have y := ib r n (by simp only [List.length_append]; omega)
      simp [encodeExpr,List.append_assoc,form,x,y,toForm]

open Storage
theorem parseLayer (L : Layer q.I q.J) (r : List Nat) (n : Nat)
    (h : (bytes q.u q.v L ++ 7 :: r).length ≤ n) :
    layer n (bytes q.u q.v L ++ 7 :: r) = some (toLayer q.u q.v L,r) := by
  induction L generalizing n with
  | nil => cases n with
    | zero => simp [bytes] at h
    | succ => rfl
  | cons z L ih =>
    obtain ⟨j,e⟩ := z
    obtain ⟨a,b,c,d,g⟩ := four q j
    cases n with
    | zero => simp [bytes] at h
    | succ n =>
      simp only [bytes,List.flatMap_cons,List.length_append,List.length_cons] at h
      have l := ih n (by unfold bytes; simp only [List.length_append,List.length_cons]; omega)
      have f := parseForm q e (bytes q.u q.v L ++ 7 :: r) n (by
        unfold bytes; simp only [List.length_append,List.length_cons]; omega)
      unfold bytes at *
      simp [g,layer,List.append_assoc,f,l,toLayer] at *

theorem parseNet (C : Circuit q.I q.J) (r : List Nat) (n : Nat)
    (h : (encodeCircuit q.u q.v C ++ r).length ≤ n) :
    net n (encodeCircuit q.u q.v C ++ r) = some (toNet q.u q.v C,r) := by
  obtain ⟨Ls,e⟩ := C
  induction Ls generalizing n with
  | nil => cases n with
    | zero => simp [encodeCircuit] at h
    | succ n =>
      simp only [encodeCircuit,List.flatMap_nil,List.nil_append,List.cons_append,List.length_cons] at h
      simp [encodeCircuit,net,parseForm q e r n (Nat.le_of_succ_le_succ h),toNet]
  | cons L Ls ih =>
    have eq : encodeCircuit q.u q.v ⟨L::Ls,e⟩ ++ r =
        6 :: (bytes q.u q.v L ++ 7 :: (encodeCircuit q.u q.v ⟨Ls,e⟩ ++ r)) := by
      simp [encodeCircuit,bytes,List.append_assoc]
    rw [eq] at h ⊢
    cases n with
    | zero => simp at h
    | succ n =>
      have l := parseLayer q L _ n (Nat.le_of_succ_le_succ h)
      have g := ih n (by simp only [List.length_cons,List.length_append] at *; omega)
      simp only [net,l,g,Option.bind_eq_bind,Option.bind_some]
      rfl

theorem parseInputs (xs : List q.I) (C : Circuit q.I q.J) (r : List Nat) (n : Nat)
    (h : (((xs.flatMap fun i => 8 :: q.u i) ++ (encodeCircuit q.u q.v C ++ r))).length ≤ n) :
    inputs n ((xs.flatMap fun i => 8 :: q.u i) ++ (encodeCircuit q.u q.v C ++ r)) =
      some (xs.map q.u,encodeCircuit q.u q.v C ++ r) := by
  induction xs generalizing n with
  | nil =>
    obtain ⟨_|⟨a,b⟩,c⟩ := C <;> cases n <;> first | rfl | simp [encodeCircuit] at h
  | cons i xs ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      have g := ih n (by simp only [List.flatMap_cons,List.length_append,List.length_cons] at *; omega)
      simp [inputs,List.append_assoc,parseName,g]

def raw : Raw := (q.xs.map q.u,toNet q.u q.v q.C,toNet q.u q.v q.D)
theorem roundTrip : decode (General.problem.render q) = some (raw q) := by
  let d := encodeCircuit q.u q.v q.D
  have i := parseInputs q q.xs q.C d _ (Nat.le_refl _)
  have a := parseNet q q.C d _ (Nat.le_refl _)
  have b := parseNet q q.D [] _ (Nat.le_refl _)
  simp only [List.append_nil] at b
  unfold d at i a
  simp only [General.problem,List.append_assoc,decode,i,a,b,Option.bind_eq_bind,Option.bind_some]
  rfl
end Steal.Code.Readback
