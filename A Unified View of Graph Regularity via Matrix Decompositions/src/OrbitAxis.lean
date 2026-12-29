import OrbitRead
namespace GraphRegularity.Gate.Orbit
open Machine Addr Cost
variable {n : ℕ}
def line (z : Bool) := lane z ⋉ lane (!z)
def lineCost (n w : ℕ) := laneCost n w+laneCost n w+1
def head (w : ℕ) (u : DistQ n) := table w [0,1] ++ vcode w u
def setting (w : ℕ) (u : DistQ n) : Env := ⟨head w u,Pack.grid n,[]⟩
theorem lineT (b : ℕ) (i : Fin n) (u : DistQ n) (z : Bool) :
    let w := precision n b
    let e := setting w u
    Runs (line z) (lineCost n w) (bank n i.val) e [] (bank n i.val)
      (store e (vector w (unitVec (z,i)))) [] := by
  intro w e
  have hm : e.mem = table w (0::1::Addr.row u) := by simp [e,setting,head,vcode,table,List.append_assoc]
  have a := laneT b i z hm rfl
  have c := laneT b i (!z) (e:=store e (vcode w (digit z i))) hm rfl
  have eq (s : Bool) : (fun j => unitVec (z,i) (s,j)) = digit (decide (s=z)) i := by
    funext j
    simp [unitVec,digit,eq_comm (a:=j) (b:=i)]
  rw [vector,eq,eq,show decide (false=z) = (!z) by cases z <;> rfl,
    show decide (true=z) = z by cases z <;> rfl]
  simpa only [store,List.append_assoc] using! a.seq c

abbrev Queue := Axis.Rows.Tape
inductive State where
  | grid (m : Store) (s : Select.Diagonal.State)
  | split (n k i j : ℕ) (m : Store) (g : Grid)
  | next (z : Bool) (n i j : ℕ) (m : Store) (g : Grid) (l : Queue)
  | run (z : Bool) (j : ℕ) (l : Queue) (s : S)
  | flip (z : Bool) (n i j : ℕ) (m : Store) (g : Grid) (l : Queue) (x y : Store)
  | push (z : Bool) (n i j : ℕ) (m : Store) (g : Grid) (l : Queue) (y : Store)
  | wipe (n : ℕ) (m : Store) (g : Grid) (l : Queue)
  | done (n : ℕ) (m : Store) (l : Queue)
def step : State → Option State
  | .grid m s =>
    match Select.Diagonal.step s with
    | some t => some (.grid m t)
    | none => match s with
      | .done n k g => some (.split n k 0 0 m g)
      | _ => none
  | .split n (k+2) i j m g => some (.split n k (i+1) (j+1) m g)
  | .split n 0 i j m g => some (.next false n i j m g [])
  | .next z n (i+1) j m g l => some (.run z j l (.go [line z] (bank n i) ⟨m,g,[]⟩ []))
  | .next false n 0 j m g l => some (.next true n j 0 m g l)
  | .next true n 0 0 m g l => some (.wipe n m g l)
  | .run z j l s =>
    match Addr.step s with
    | some t => some (.run z j l t)
    | none => match s with
      | .go [] r ⟨m,g,x⟩ [] => some (.flip z (r .size) (r .i) j m g (none::l) x [])
      | _ => none
  | .flip z n i j m g l (x::t) y => some (.flip z n i j m g l t (x::y))
  | .flip z n i j m g l [] y => some (.push z n i j m g l y)
  | .push z n i j m g l (x::t) => some (.push z n i j m g (some x::l) t)
  | .push z n i j m g l [] => some (.next z n i j m g l)
  | .wipe n m (_::g) l => some (.wipe n m g l)
  | .wipe n m [] l => some (.done n m l)
  | _ => none
end GraphRegularity.Gate.Orbit
