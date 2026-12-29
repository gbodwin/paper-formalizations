import Spanning.FiniteEdit

namespace Spanning.Memory.Register
open Sampling Sampling.Machine Random Bounds CPU
variable {n L R k : ℕ} {a : Index (Vertex n)}

def bin (d : W L) : CPU.Task (W L) :=
  let z := size (plus d (enc L 1)) L (enc L 0) (enc L 1)
  ⟨minus (z.val.getD (enc L 0)) (enc L 1),z.steps+3⟩

theorem get_val (z : Option (W L)) :
    (z.getD (enc L 0)).val = (z.map Fin.val).getD 0 := by
  cases z
  · exact zero _
  · rfl

theorem bin_eq (h : Limits n L R) (I : Input n) (x : Vertex n) (e : 0 < I.degree x) :
    let z := doubleLoop (I.degree x+1) L 0 1
    let q := bin (enc L (I.degree x))
    q.val.val = Nat.log 2 (I.degree x) ∧ q.steps = z.steps+3 ∧
      z.val.getD 0-1 = Nat.log 2 (I.degree x) := by
  have cap := (bin_lt h I x e.ne').2
  have d := exact_enc (smaller cap (Nat.le_succ _))
  have p : (plus (enc L (I.degree x)) (enc L 1)).val = I.degree x+1 := by
    rw [plus_eq (by rw [d,one]; exact cap),d,one]
  have same : Same (plus (enc L (I.degree x)) (enc L 1)) (I.degree x+1) := by
    intro y _
    rw [p]
  have c := width_steps (space h) same L (enc L 0) (enc L 1)
    (by rw [zero]; omega) (by rw [zero,one,pow_zero])
  rw [zero,one] at c
  have b : (doubleLoop (I.degree x+1) L 0 1).val.getD 0-1 = Nat.log 2 (I.degree x) := by
    rw [(double_correct ..).1]
    have z := floor_bin e ((I.degree_small x).trans_le h.basic.2.2.1)
    unfold Random.width at z
    cases y : (findWidth (I.degree x+1) L 0 1).1 with
    | none => rw [y] at z; contradiction
    | some i => rw [y] at z; exact Option.some.inj z
  dsimp only
  refine ⟨?_,?_,b⟩
  · simp only [bin,minus_eq,one,get_val]
    rw [← b,← c]
    rfl
  · rw [← c]
    rfl

end Spanning.Memory.Register
