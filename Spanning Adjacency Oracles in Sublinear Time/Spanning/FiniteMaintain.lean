import Spanning.FiniteJoin

namespace Spanning.Memory.Register
open Sampling Sampling.Machine Random Bounds CPU
variable {n L R b f : ℕ} {a : Live (Vertex n)} {H : RAM.Heap}

def incr (L b : ℕ) := (plus (enc L b) (enc L 1)).val

theorem incr_eq (s : Space n L) (yes : b < L) : incr L b = b+1 := by
  have p : Fits L (b+1) := smaller s.total (by omega)
  have e := exact_enc (smaller p (Nat.le_succ b))
  rw [incr,plus_eq (by rw [e,one]; exact p),e,one]

def change (L : ℕ) (a : Live (Vertex n)) (d : Vertex n → ℕ)
    (o : Order n) (b : ℕ) (H : RAM.Heap) (e : Option (Edge n)) :
    CPU.Task (Live (Vertex n) × RAM.Heap) :=
  match e with
  | none =>
    let v := resetSlots L a d o (incr L b)
    ⟨(v.val,H),1+(1+(v.steps+0))⟩
  | some x =>
    let lo := power L b
    let z := mergeAt L a d lo (plus lo lo) x
    let t := path L H x
    ⟨(z.val,t.val),1+(1+(1+(z.steps+(t.steps+0))))⟩

theorem change_eq (h : Limits n L R) (z : Safe a H b L (f+1)) (I : Input n)
    (o : Order n) (yes : b < L) {e : Option (Edge n)} (t : Retained a b e) :
    Register.change L a I.degree o b H e = maintain L a I.degree o b H e := by
  have tag : Tags L a := fun x => ((fields z (space h)).2.2.2 x).2
  cases e with
  | none =>
    simp only [Register.change,incr_eq (space h) yes,resetSlots_eq h tag I o yes]
    rfl
  | some x =>
    obtain ⟨left,right⟩ := power_eq h yes.le
    have e : 2^b+2^b = 2^(b+1) := by rw [pow_succ]; omega
    apply task_ext <;> simp only [Register.change,mergeAt_eq h z I yes t _ _ left right,
      path_eq h z x,maintain,seq_val,seq_steps,ret_val,ret_steps,jump,bitAt,CPU.add,e]

end Spanning.Memory.Register
