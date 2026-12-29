import Spanning.FiniteBuild

namespace Spanning.Memory.Register
open Sampling Sampling.Machine Random Bounds CPU
variable {n L R b f : ℕ} {a : Live (Vertex n)} {H : RAM.Heap}

def removeSlots (L : ℕ) (c : Chain (Vertex n)) (d : Vertex n → ℕ) :
    ℕ → W L → Index (Vertex n) → CPU.Task (Index (Vertex n))
| 0, _, r => ⟨r,1⟩
| k+1, p, r =>
  let x := c.vertex p.val
  let t := enc L (c.tail p.val)
  let y := adjust L false r d x
  let q := removeSlots L c d k t y.val
  ⟨q.val,2+(y.steps+(3+q.steps))⟩

theorem remove_slots (h : Limits n L R) (I : Input n) (c : Chain (Vertex n))
    (cap : ∀ i, Fits L (c.tail i)) (k : ℕ) (p : W L) {r : Index (Vertex n)} (ok : Rows r n) :
    removeSlots L c I.degree k p r = dropLoop L c I.degree k p.val r := by
  induction k generalizing p r with
  | zero => rfl
  | succ k ih =>
    have d : ∀ x, I.degree x < 2^L := fun x => (I.degree_small x).trans_le h.basic.2.2.1
    have r' : Rows (changeRow L false r I.degree (c.vertex p.val)).val n := by
      rw [(change_spec false r I.degree _ (d _)).1]
      exact delete_ok ok I.degree _
    have q := ih (enc L (c.tail p.val)) r'
    rw [exact_enc (cap _)] at q
    apply task_ext <;>
      simp only [removeSlots,dropLoop,seq_val,seq_steps,iterate,load,adjust_pop h ok I,
        q]
    omega

def removeGroup (L : ℕ) (m : Memory.Table (Vertex n)) (d : Vertex n → ℕ)
    (useRow : Bool) (i : Vertex n) (r : Index (Vertex n)) : CPU.Task (Index (Vertex n)) :=
  if useRow then
    let z := removeSlots L m.mem d (enc L (m.count i)).val (enc L (m.head i)) r
    ⟨z.val,3+z.steps⟩
  else ⟨r,1⟩

theorem remove_group (h : Limits n L R) (z : Safe a H b L f) (I : Input n)
    (active : Bool) (i : Vertex n) {r : Index (Vertex n)} (ok : Rows r n) :
    removeGroup L a.table I.degree active i r = subtractRow L a.table I.degree active i r := by
  obtain ⟨_,_,p,t⟩ := fields z (space h)
  cases active with
  | false => rfl
  | true =>
    apply task_ext <;>
      simp only [removeGroup,ite_true,exact_enc (t i).2,remove_slots h I _ (fun v => (p v).1) _ _ ok,
        exact_enc (t i).1,subtractRow,seq_val,seq_steps,test,load]
    omega

end Spanning.Memory.Register
