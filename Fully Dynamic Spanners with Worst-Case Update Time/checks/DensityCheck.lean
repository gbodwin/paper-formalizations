import Approved
open DynamicSpanners DynamicSpanners.Regroup DynamicSpanners.Regroup.Link
open DynamicSpanners.Density Finset

def enc {n : Nat} (g : Graph (Fin n)) :=
  ((g.image (toLex : Fin n × Fin n → Fin n ×ₗ Fin n)).sort.map ofLex).foldl (fun z e => z + 2^(e.1.val*n+e.2.val)) 0

def runTest (n k a : Nat) (es : List Nat) : IO Unit := do
  if h : 0<n then
    let S := ((List.finRange n).filter (fun v => a.testBit v.val)).toFinset
    let mut G : Graph (Fin n) := ∅
    let mut w := DynamicSpanners.Regroup.Link.empty (V:=Fin n)
    let mut secondary := w
    let mut live : List (Fin n × Fin n) := []
    let mut pending := live
    let mut M := 0
    let mut N := 0
    let mut ticks := 0
    for i in es do
      let e := ((⟨(i/n)%n,Nat.mod_lt _ h⟩,⟨i%n,Nat.mod_lt _ h⟩) : Fin n × Fin n)
      G := flip G e
      let F := extra k G
      let diff := (F \ w.graph) ∪ (w.graph \ F)
      for r in (diff.image (toLex : Fin n × Fin n → Fin n ×ₗ Fin n)).sort.map ofLex do
        w := (edit (span n k M) w r).1
        let d := if r ∈ F then none else some r
        live := if r ∈ F then r::live else live.erase r
        let K := span n k N
        if r ∈ F || r ∈ secondary.graph then secondary := (edit K secondary r).1
        for b in (rest pending d).take 8 do secondary := (edit K secondary b).1
        pending := Density.advance pending d
        ticks := ticks+1
        if ticks == duration N then
          if !pending.isEmpty then throw (IO.userError "unfinished")
          w := secondary
          M := N
          N := live.length
          pending := live
          ticks := 0
          secondary := DynamicSpanners.Regroup.Link.empty
      let K := span n k M
      let book := views G w K
      let line := [enc (cut k G),enc F,enc (reserve k G),enc w.graph,enc secondary.graph,
        enc pending.toFinset,K,book.card,enc (spokes S book),
        book.sum fun row => 2^(row.1.val*(2^n)+row.2.sum fun v => 2^v.val)]
      IO.println (String.intercalate " " (line.map toString))

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match (line.trimAscii.toString.splitOn " ").map String.toNat! with
    | n::k::a::es => runTest n k a es
    | _ => throw (IO.userError "bad input")
