import Align
open DynamicSpanners DynamicSpanners.Regroup DynamicSpanners.Regroup.Link Finset

def encode {n : Nat} (g : Graph (Fin n)) :=
  ((g.image (toLex : Fin n × Fin n → Fin n ×ₗ Fin n)).sort.map ofLex).foldl (fun z e => z + 2^(e.1.val*n+e.2.val)) 0

def tester (n K d D a : Nat) (es : List Nat) : IO Unit := do
  if h : 0<n then
    let S := ((List.finRange n).filter (fun v => a.testBit v.val)).toFinset
    let keys := ((S ×ˢ univ).image (toLex : Fin n × Fin n → Fin n ×ₗ Fin n)).sort.map ofLex
    let mut m := Restore.start (Fin n)
    let mut t : Restore.Table (Fin n) := fun _ => ∅
    let mut r : Align.ClusterMap (Fin n) := ⟨fun _ => none,∅⟩
    let tags := none :: (List.finRange n).map some
    let val := fun j : Option (Fin n) => (j.map Fin.val).getD n
    for i in es do
      let e := ((⟨(i/n)%n,Nat.mod_lt _ h⟩,⟨i%n,Nat.mod_lt _ h⟩) : Fin n × Fin n)
      let count := Align.billMap m.store.graph e S r
      r := Align.rewriteAt m.store.graph S e r
      let cost := Align.bill3 K m.store S e
      let newTable := Align.patch3 K m.store S e t
      let cache := keys.map fun p => (p,newTable p)
      t := fun p => (cache.lookup p).getD ∅
      m := Restore.advance K (Restore.threshold K d D) m e
      let X := spokes S (Restore.panels K m.store)
      let A := X ∪ (S ×ˢ univ).biUnion fun p => pick (t p)
      let mut heads := 0
      let mut pairs := 0
      let mut queries := 0
      for j in tags do
        for v in List.finRange n do
          let B := Align.byHead r v j
          for u in List.finRange n do
            if u ∈ B then heads := heads+2^(val j*n*n+u.val*n+v.val)
        for i in tags do
          let pos := (val i*(n+1)+val j)*n*n
          pairs := pairs + 2^pos * encode (Align.byPair r i j)
          for u in List.finRange n do
            for v in List.finRange n do
              if Align.member r i j u v then
                queries := queries+2^(pos+u.val*n+v.val)
      let allKeys := cache.foldl (fun z q =>
        z + 2^((q.1.1.val*n+q.1.2.val)*n*n) * encode q.2) 0
      let labels := (List.finRange n).foldl (fun z v => z*(n+1)+val (r.tag v)) 0
      let line := [encode m.store.graph, encode m.paid, encode X, encode A, allKeys,
        labels, heads, pairs, queries, count, cost]
      IO.println (String.intercalate " " (line.map toString))

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match (line.trimAscii.toString.splitOn " ").map String.toNat! with
    | n::k::d::b::a::es => tester n k d b a es
    | _ => throw (IO.userError "bad input")
