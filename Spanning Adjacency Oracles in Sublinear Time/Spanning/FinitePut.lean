import Spanning.FiniteStack
import Spanning.FiniteConnected

namespace Spanning.Memory.Register
open Sampling Sampling.Machine Random Bounds CPU
variable {n L R b f : ℕ} {a : Live (Vertex n)} {H : RAM.Heap}

def path (L : ℕ) (H : RAM.Heap) (e : Edge n) : CPU.Task RAM.Heap :=
  let key := offset n (enc L e.2.val) (enc L e.1.val)
  let q := buildPath H (enc L H.top) key (height n)
  ⟨q.val,2+q.steps⟩

theorem edge_addr (h : Limits n L R) (e : Edge n) :
    (offset n (enc L e.2.val) (enc L e.1.val)).val = Spanning.address e := by
  have w := (within h).1
  have u := exact_enc (smaller w e.1.isLt.le)
  have v := exact_enc (smaller w e.2.isLt.le)
  have nn := exact_enc w
  have le : Bounds.Fits L (e.2.val*n+e.1.val) :=
    smaller (within h).2 (address_safe n e.2.val e.1.val n e.2.isLt e.1.isLt).le
  have p : (mul (enc L e.2.val) (enc L n)).val = e.2.val*n := by
    rw [mul_eq (by rw [v,nn]; exact smaller le (Nat.le_add_right ..)),v,nn]
  rw [offset,plus_eq (by rw [p,u]; exact le),p,u,Spanning.address,Nat.add_comm,Nat.mul_comm]

theorem path_eq (h : Limits n L R) (z : Safe a H b L (f+1)) (e : Edge n) :
    path L H e = install H (height n) e := by
  have cap := (trie_range h z e (height n) (Spanning.address e) le_rfl le_rfl).2.2
  have p := exact_enc (smaller cap (Nat.le_add_right ..))
  apply task_ext
  · simp only [path,Register.build_eq z.heap _ _ cap,p,edge_addr h e,(install_spec H e).1,
      RAM.update]
  · simp only [path,build_cost,install,seq_steps,times,add,(insert_spec ..).2]
    omega

def maintainTrie (L : ℕ) (a : Live (Vertex n)) (d : Vertex n → ℕ)
    (o : Order n) (b : ℕ) (H : RAM.Heap) (e : Option (Edge n)) :
    CPU.Task (Live (Vertex n) × RAM.Heap) := do
  jump
  match e with
  | none =>
    let j ← add b 1
    let v ← rebuild L a d o j
    pure (v,H)
  | some x =>
    let low ← bitAt b
    let high ← add low low
    let z ← combine L a d low high x
    let t ← path L H x
    pure (z,t)

theorem maintainTrie_eq (h : Limits n L R) (z : Safe a H b L (f+1)) (I : Input n)
    (o : Order n) (e : Option (Edge n)) :
    maintainTrie L a I.degree o b H e = maintain L a I.degree o b H e := by
  cases e with
  | none => rfl
  | some x => simp only [maintainTrie,maintain,path_eq h z x]

end Spanning.Memory.Register
