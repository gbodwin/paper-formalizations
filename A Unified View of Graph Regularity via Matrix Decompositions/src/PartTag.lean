import PartTiles
namespace GraphRegularity.Gate.Trial.Partition.Looped
open Machine Addr Cost Handoff
variable {n k U κ : ℕ} {ε : ℚ} {g : Fin n → Fin n → Bool}
variable {V : Type} [DecidableEq V]
namespace Guard
abbrev Packet := List (Option (Bool × Bool))
structure Scan where
  n : ℕ
  a : ℕ
  s : ℕ
  d : ℕ
  bit : Bool
  tag : Tape
  x : Tape
  m : Store
def zero : Scan := ⟨0,0,0,0,false,[],[],[]⟩
def put (c : Option (Bool × Bool)) (z : Scan) : Scan :=
  match c with
  | none => {z with n:=z.n+1,a:=z.a+z.bit.toNat,bit:=false,tag:=z.bit::z.tag}
  | some (b,h) => {z with s:=z.s+b.toNat,d:=z.d+(h && b).toNat,bit:=b || z.bit,x:=b::z.x,m:=.inr (b,true)::.inl false::z.m}
def entry (g : Fin n → Fin n → Bool) (i : Fin n) (l : List (Fin n)) : Packet :=
  l.map fun j => some (g i j,decide (j=i))
def rows (g : Fin n → Fin n → Bool) (l : List (Fin n)) : Packet :=
  l.flatMap fun i => none :: entry g i (Key.vs n)
def tally (v : Fin n → Bool) (l : List (Fin n)) := (l.map fun i => (v i).toNat).sum
theorem line (g : Fin n → Fin n → Bool) (i : Fin n) (l : List (Fin n)) (z : Scan) :
    let y := Edges.cells g i l
    (entry g i l).foldr put z =
      {z with s:=z.s+tally (g i) l,d:=z.d+tally (fun j => decide (j=i) && g i j) l,bit:=y.any id || z.bit,x:=y++z.x,m:=Empty.stream y++z.m} := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    dsimp only at *
    have u (t : Tape) : Empty.stream (g i j::t) = .inr (g i j,true)::.inl false::Empty.stream t := by
      cases g i j <;> rfl
    rw [show entry g i (j::l)=some (g i j,decide (j=i))::entry g i l from rfl,List.foldr_cons,ih]
    simp only [put,Edges.cells,List.map_cons,tally,List.sum_cons,List.any_cons,List.cons_append,
      u,Bool.or_assoc,id_eq]
    congr 1 <;> omega
end Guard
end GraphRegularity.Gate.Trial.Partition.Looped
