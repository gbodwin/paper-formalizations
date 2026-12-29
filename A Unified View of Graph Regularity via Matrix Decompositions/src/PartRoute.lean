import PartDecision
import PartInspect
namespace GraphRegularity.Gate.Trial.Partition.Looped
open Machine Addr Cost Handoff
variable {n k U κ : ℕ} {ε : ℚ} {g : Fin n → Fin n → Bool}
variable {V : Type} [DecidableEq V]
abbrev Source := ℕ × ℕ × Store × Guard.Packet
abbrev Spare := (ℕ × Tape × Tape) ⊕ (ℕ × ℕ × Store × Store)
def data (k κ : ℕ) (ε : ℚ) (g : Fin n → Fin n → Bool) : Source :=
  (k,κ,Compact.pack (Orbit.fields n (8*κ) (ε/2)),(Guard.rows g (Key.vs n)).reverse)
def split (a : Bool × Guard.Bundle) (z : ℕ × ℕ × Store) : (Raw ⊕ Pad) × Spare :=
  let (k,j,h) := z
  let (b,n,i,f,t,m) := a
  if b then (.inl ((n,k,j),h,m),.inl (i,f,t))
  else (.inr (n,i,f,t),.inr (k,j,h,m))
def route : Box Source ((Raw ⊕ Pad) × Spare) :=
  Guard.inspect.route (fun (k,j,h,m) => (m,(k,j,h))) split
def overhead (n : ℕ) := Box.join (n*(n+1)) (n*n+n+1+1)
def output (k κ : ℕ) (ε : ℚ) (g : Fin n → Fin n → Bool) : (Raw ⊕ Pad) × Spare :=
  if (TableRun.guardDP (graphQ g)).1 then
    (.inl (raw k κ (ε/2) (graphQ g)),.inl (active g,tags (flags g) (Key.vs n),Key.Finish.graph g))
  else (.inr (feed g),.inr (k,κ,Compact.pack (Orbit.fields n (8*κ) (ε/2)),Compact.pack (Compact.matrix (graphQ g))))
theorem routeT (bin : Loops.Binary (pack (graphQ g))) (k κ : ℕ) (ε : ℚ) :
    route.Runs (overhead n) (data k κ ε g) (output k κ ε g) := by
  let l := Key.vs n
  have hl : l.length = n := List.length_finRange
  have j := Guard.inspectT (Guard.rows g l)
  dsimp only at j
  rw [Guard.unpack,Guard.size,hl] at j
  have v := Guard.massLe g l
  have t := Guard.tallyLe (fun i => g i i) l
  rw [hl] at v t
  have z := j.mono (show Box.join (n*(n+1)) ((Guard.packet g l).s+(Guard.packet g l).d+1+1) ≤ overhead n by
    unfold overhead Box.join Guard.packet
    dsimp only
    gcongr)
  have e : Empty.stream (Key.Finish.graph g) = Compact.pack (Compact.matrix (graphQ g)) := by
    simp [Empty.stream,Key.Finish.graph,Edges.matrix,Edges.cells,Key.vs,List.map_flatMap,Compact.matrix,
      Addr.row,Function.comp_def,graphQ,bitQ]
  unfold route
  apply Box.wiring _ _ _ (k,κ,Compact.pack (Orbit.fields n (8*κ) (ε/2))) z
  · rfl
  · unfold split output
    rw [←Guard.criterion bin]
    change (if Guard.vote g then
      (Sum.inl ((l.length,k,κ),_,Empty.stream (Key.Finish.graph g)),Sum.inl (active g,_,_))
      else (Sum.inr (l.length,active g,_,_),Sum.inr (k,κ,_,Empty.stream (Key.Finish.graph g)))) = _
    rw [e,hl];rfl
end GraphRegularity.Gate.Trial.Partition.Looped
