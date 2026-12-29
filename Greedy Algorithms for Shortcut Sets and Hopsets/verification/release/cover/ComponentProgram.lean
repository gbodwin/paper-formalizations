import Banks

/- A flat, sparse input adapter for the native cover tape. It never loops
over ambient labels. Bank 1 is read-only. Bank 13 is write-only. -/
namespace ShortcutRAM.Components
open Cmd E

def number := atWord 1 2
def fromAt (j : E) := atWord 1 (2*j+1)
def toAt (j : E) := atWord 1 (2*j+2)
def leader (v : E) := atWord 10 v
def lastOf (v : E) := atWord 11 (leader v)

def linkEdge (x y : E) :=
  store 13 (3+2*r 8) x >>ₛ store 13 (4+2*r 8) y >>ₛ up 8

/-- Lists are one-based, with zero marking their ends. -/
def build := doFor 9 1 number fun i =>
  let j := i+1
  let u := fromAt j
  let v := toAt j
  store 3 j (atWord 4 u) >>ₛ store 4 u j >>ₛ
  store 5 j (atWord 6 v) >>ₛ store 6 v j

/-- In the transpose pass link new vertices in discovery order.
The root is always the first member of the line. -/
def enter (rev : Bool) (v : E) :=
  let seen := if rev then 12 else 7
  put 5 v >>ₛ guard (atWord seen (r 5) =ₛ 0) (
    store seen (r 5) 1 >>ₛ
    (if rev then
      guard (r 2 =ₛ 0) (put 10 (r 5)) >>ₛ
      guard (r 2) (linkEdge (atWord 11 (r 10)) (r 5)) >>ₛ
      store 10 (r 5) (r 10) >>ₛ store 11 (r 10) (r 5)
     else put 10 0) >>ₛ
    up 2 >>ₛ store 8 (r 2) (r 5))

def nextSeed (rev : Bool) :=
  if rev then
    guard (r 4) (enter true (atWord 9 (r 4)) >>ₛ put 4 (r 4-1))
  else
    guard (r 3 <ₛ 2*number) (enter false (atWord 1 (3+r 3)) >>ₛ up 3)

def retire (rev : Bool) :=
  (if rev then put 10 (r 10) else up 4 >>ₛ store 9 (r 4) (r 7)) >>ₛ
  put 2 (r 2-1)

/-- A step consumes one seed, scans one arc, retires one vertex, or idles.
Registers 11 and 6 freeze the two branch choices. -/
def step (rev : Bool) :=
  let first := if rev then 6 else 4
  let tail := if rev then 5 else 3
  let target := if rev then fromAt else toAt
  put 11 (r 2) >>ₛ guard (r 11 =ₛ 0) (nextSeed rev) >>ₛ
  guard (r 11) (
    put 7 (atWord 8 (r 2)) >>ₛ put 6 (atWord first (r 7)) >>ₛ
    guard (r 6 =ₛ 0) (retire rev) >>ₛ
    guard (r 6) (store first (r 7) (atWord tail (r 6)) >>ₛ enter rev (target (r 6))))

def walk (rev : Bool) := doFor 9 5 (5*number) (fun _ => step rev)

def joinLines := doFor 9 1 number fun i =>
  let u := fromAt (i+1)
  let v := toAt (i+1)
  guard ((leader u =ₛ leader v) =ₛ 0) (linkEdge (lastOf u) (leader v))

def finish := store 13 0 (atWord 1 0) >>ₛ store 13 1 (atWord 1 1) >>ₛ store 13 2 (r 8)
def program := build >>ₛ walk false >>ₛ walk true >>ₛ joinLines >>ₛ finish

def config (n : Nat) (edges : Records) : Config := ⟨n+edges.size,edges⟩

def readPairs (c : Config) : Nat → Result
  | 0 => (∅,4)
  | j+1 =>
    let p := readPairs c j
    let e := c.input[j]?.getD (0,0)
    (wr c (wr c p.1 1 (3+2*j) e.1) 1 (4+2*j) e.2,p.2+32)

def loadInput (n ell : Nat) (edges : Records) : Result :=
  let c := config n edges
  let p := readPairs c edges.size
  (wr c (wr c (wr c p.1 1 0 n) 1 1 ell) 1 2 edges.size,p.2+32)

def transform (n ell : Nat) (edges : Records) : Result :=
  let s := loadInput n ell edges
  let t := program.run (config n edges) s.1
  (t.1,s.2+t.2+4)

end ShortcutRAM.Components
