import Spanning.FiniteBin

namespace Spanning.Memory.Register
open Sampling Sampling.Machine Random Bounds CPU
variable {n L R k : ℕ} {a : Index (Vertex n)}

def adjust (L : ℕ) (ins : Bool) (a : Index (Vertex n)) (d : Vertex n → ℕ)
    (x : Vertex n) : CPU.Task (Index (Vertex n)) :=
  let u := enc L (d x)
  if 0 < u.val then
    let i := bin u
    let z := update L ins a i.val.val u.val x
    ⟨z.val,3+i.steps+z.steps⟩
  else ⟨a,3⟩

theorem adjust_eq (h : Limits n L R) (I : Input n) (x : Vertex n) (ins : Bool)
    (r : ∀ i < L, update L ins a i (I.degree x) x = updateRow ins a i (I.degree x) x) :
    adjust L ins a I.degree x = changeRow L ins a I.degree x := by
  have d := exact_enc (smaller (within h).1 (I.degree_small x).le)
  by_cases e : 0 < I.degree x
  · obtain ⟨p,c,b⟩ := bin_eq h I x e
    have t := r _ (bin_lt h I x e.ne').1
    apply task_ext <;> simp only [adjust,d,e,ite_true,p,c,t,changeRow,seq_val,seq_steps,
      test,load,lt,decide_eq_true_eq,CPU.add,jump,sub,b]
    omega
  · apply task_ext <;> simp [adjust,d,e,changeRow,test,load,lt]

theorem adjust_push (h : Limits n L R) (r : Rows a k) (kn : k < n)
    (I : Input n) (x : Vertex n) :
    adjust L true a I.degree x = changeRow L true a I.degree x :=
  adjust_eq h I x _ (fun _ row => update_insert h row r kn I x)

theorem adjust_pop (h : Limits n L R) (r : Rows a n) (I : Input n) (x : Vertex n) :
    adjust L false a I.degree x = changeRow L false a I.degree x :=
  adjust_eq h I x _ (fun i _ => update_erase h r i I x)

end Spanning.Memory.Register
