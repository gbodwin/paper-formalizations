import PathDiscrepancy.WordLayer

namespace PathDiscrepancy.Search.Word
variable {V R : Type*} [DecidableEq V] {d b : ℕ}

def pair (a : V → V → Prop) [DecidableRel a] (u : V → V → BitVec d)
    (L : List V) (x y : V) :=
  let (T,bill) := build a u L y L.length
  let (p,c) := step a u y T x
  (clean p,bill+c+cleanWork p)

def run (a : V → V → Prop) [DecidableRel a] (u : V → V → BitVec d) (L : List V) :=
  let outs := L.map fun x => L.map fun y => pair a u L x y
  (outs.flatMap fun t => t.map Prod.fst,(outs.map (fun t => (t.map Prod.snd).sum)).sum)

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {a : V → V → Prop} [DecidableRel a] {L : List V}
variable {w : V → V → R} {r : R} {z : V → V → ℤ}

theorem pair_eq (pos : 0 < r) (repr : ∀ x y, (z x y : R) = r*w x y)
    (scale : ∀ x y, (z x y).natAbs ≤ 2^b) (x y : V) :
    pair a (encode (width L.length b) z) L x y =
      (path a w L x y,oneWork a w L x y) := by
  unfold pair
  rw [build_eq pos repr scale le_rfl]
  dsimp only
  rw [step_eq pos repr scale le_rfl]
  rfl

theorem run_eq (pos : 0 < r) (repr : ∀ x y, (z x y : R) = r*w x y)
    (scale : ∀ x y, (z x y).natAbs ≤ 2^b) :
    run a (encode (width L.length b) z) L = (rows a w L,allWork a w L) := by
  simp only [run,List.flatMap_map,List.map_map,Function.comp_def,pair_eq pos repr scale,
    rows,allWork]

theorem run_limit (pos : 0 < r) (repr : ∀ x y, (z x y : R) = r*w x y)
    (scale : ∀ x y, (z x y).natAbs ≤ 2^b) :
    let n := L.length
    let out := run a (encode (width n b) z) L
    out.1 = rows a w L ∧ out.2 ≤ n * (n * perPair n) := by
  dsimp only
  rw [run_eq pos repr scale]
  exact ⟨rfl,all_le⟩

end PathDiscrepancy.Search.Word
