import AddrLeaf
namespace GraphRegularity.Gate.Join
open TableRun
variable {V : Type} [DecidableEq V] [Fintype V] {r : ℕ}
def cap (n D r : ℕ) := (n+1)*(D+1)^(2*r)
def bound (n D r : ℕ) := cap n D r * per n (cap n D r)+1
theorem fork (vs : List V) (hv : vs.length = Fintype.card V)
    (w : V → ℚ) (C : Fin r → Cut V) (D : ℕ) (a b : Dynamic.Tree V) :
    let l := (build w C D a).1
    let t := (build w C D b).1
    (Trace.advance step)^[bound vs.length D r]
      (.next (Pool.saved vs l) (Pool.saved vs t) []) =
      .done (Pool.saved vs t) (Pool.input vs (merge l t)) := by
  intro l t
  have h := generated vs l t []
  rw [List.append_nil] at h
  have p : l.length ≤ cap vs.length D r := by rw [hv]; exact TableRun.size w C D a
  have q : t.length ≤ cap vs.length D r := by rw [hv]; exact TableRun.size w C D b
  exact ((Within.exactT h).mono (show l.length*per vs.length t.length+1 ≤ bound vs.length D r by
    unfold bound per scanTime; gcongr)).run rfl

omit [Fintype V] in
theorem poolLength (vs : List V) (L : List (Finset V)) :
    (Pool.input vs L).length = L.length*(vs.length+1) := by
  induction L with
  | nil => simp [Pool.input]
  | cons x l ih =>
    rw [Pool.inputCons,List.length_append,ih,List.length_cons,Nat.succ_mul]
    simp [row,mask]

/-- The raw join cannot directly replace the compressed pool at the scan interface.
Even at rank zero on two leaves the encoded lengths must differ. -/
theorem boundary (vs : List (Fin 2)) (w : Fin 2 → ℚ) (C : Fin 0 → Cut (Fin 2)) (D : ℕ) :
    let l := Dynamic.Tree.leaf (0 : Fin 2)
    let t := Dynamic.Tree.leaf (1 : Fin 2)
    (Pool.input vs (build w C D (.fork l t)).1).length <
    (Pool.input vs (merge (build w C D l).1 (build w C D t).1)).length := by
  intro l t
  have p := TableRun.size w C D (.fork l t)
  rw [poolLength,poolLength,merge_length]
  simp only [Fintype.card_fin,mul_zero,pow_zero,mul_one] at p
  exact Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt p (by decide : 2+1 < 2*2)) (by omega)
end GraphRegularity.Gate.Join
