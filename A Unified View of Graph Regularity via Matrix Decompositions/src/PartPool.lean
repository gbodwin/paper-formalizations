import PartTiles
namespace GraphRegularity.Gate.Trial.Partition.Looped
open Machine Addr Cost Handoff
variable {n k U κ : ℕ} {ε : ℚ} {g : Fin n → Fin n → Bool}
variable {V : Type} [DecidableEq V]
abbrev Pad := ℕ × ℕ × Tape × Tape
def pad : Box Pad (ℕ × Rows × Tape) :=
  Exhaust.generate.route (fun (n,a,f,x) => (a,(n,f,x))) (fun (a,r) (n,f,x) => (a,(n,f,r),x)) ▷▷
  drainN.route id (fun _ y => y) ▷▷
  tiles.route id (fun (n,f,r) x => (f,n,r,x)) ▷▷ (wipe Bool).route id (fun _ y => y)
def cost (n a : ℕ) :=
  Box.join (Exhaust.buildCost a) (Box.join a (Box.join (wall n a) n))
def flags (g : Fin n → Fin n → Bool) := TableRun.marked (graphQ g)
def active (g : Fin n → Fin n → Bool) := ((Key.vs n).filter (flags g)).length
def feed (g : Fin n → Fin n → Bool) : Pad :=
  (n,active g,tags (flags g) (Key.vs n),Key.Finish.graph g)
theorem exactList (g : Fin n → Fin n → Bool) :
    sets (flags g) (Key.vs n) = TableRun.padList (graphQ g) (Key.vs n) := by
  simp only [sets,expand,slices,flags,TableRun.padList,Key.vs,List.length_finRange,
    Fintype.card_fin,List.range_eq_range']
  rfl
theorem padT (g : Fin n → Fin n → Bool) :
    pad.Runs (cost n (active g)) (feed g)
      (n,Pool.input (Key.vs n) (TableRun.padList (graphQ g) (Key.vs n)),Key.Finish.graph g) := by
  let a := active g
  let f := tags (flags g) (Key.vs n)
  let x := Key.Finish.graph g
  let p := Pool.input (Key.vs n) (TableRun.padList (graphQ g) (Key.vs n))
  have j := Exhaust.generateT a
  rw [←Exhaust.blockEq] at j
  have t := tilesT (flags g) (Key.vs n) (List.nodup_finRange _)
  dsimp only at t
  rw [exactList,show (Key.vs n).length=n by simp [Key.vs]] at t
  have v := wipeT f
  rw [show f.length=n by simp [f,tags,Key.vs]] at v
  unfold pad
  refine Box.Runs.seqT (y:=(a,(n,f,Exhaust.block a),x)) ?_ (Box.Runs.seqT
    (y:=((n,f,Exhaust.block a),x)) ?_ (Box.Runs.seqT (y:=(f,n,p,x)) ?_ ?_))
  · apply Box.wiring _ _ _ (n,f,x) j <;> rfl
  · apply Box.wiring _ _ _ ((n,f,Exhaust.block a),x) (drainNT a) <;> rfl
  · apply Box.wiring _ _ _ x t <;> rfl
  · apply Box.wiring _ _ _ (n,p,x) v <;> rfl
end GraphRegularity.Gate.Trial.Partition.Looped
