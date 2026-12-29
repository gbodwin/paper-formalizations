import Spanning.FiniteTicket

namespace Spanning.Memory.Register
open RAM Bounds
variable {n L k : ℕ} {H : Heap}

/-- Keep the word-valued pointer banks in the existing natural-indexed
heap model. Both reads and writes below take word addresses. -/
def push (H : Heap) (b : Bool) (l r : W L) : Heap :=
  let p := plus (enc L H.top) (enc L 1)
  ⟨p.val,Function.update H.cells p.val ⟨b,l.val,r.val⟩⟩

theorem push_eq (s : Bounds.Fits L (H.top+1)) (b : Bool) (l r : W L) :
    push H b l r = alloc H ⟨b,l.val,r.val⟩ := by
  have z := exact_enc (smaller s (Nat.le_succ H.top))
  have p : (plus (enc L H.top) (enc L 1)).val = H.top+1 := by
    rw [plus_eq (by rw [z,one]; exact s),z,one]
  simp only [push,p,alloc]

def halve (x : W L) := enc L (x.val/2)

theorem halve_eq (x : W L) : (halve x).val = x.val/2 :=
  exact_enc (smaller x.isLt (Nat.div_le_self _ _))

def buildPath (H : Heap) (p x : W L) : ℕ → CPU.Task Heap
| 0 => ⟨push H true (enc L 0) (enc L 0),5⟩
| k+1 =>
  let l := enc L (H.cells p.val).left
  let r := enc L (H.cells p.val).right
  let d := x.val%2 = 0
  let q := buildPath H (if d then l else r) (halve x) k
  let t := enc L q.val.top
  ⟨if d then push q.val false t r else push q.val false l t, q.steps+20⟩

theorem build_cost (H : Heap) (p x : W L) (k : ℕ) :
    (buildPath H p x k).steps = 20*k+5 := by
  induction k generalizing p x with
  | zero => rfl
  | succ k ih =>
    simp only [buildPath,ih]
    omega

theorem build_eq (h : HeapOK H) (p x : W L) (s : Bounds.Fits L (H.top+(k+1))) :
    (buildPath H p x k).val = (put H p.val x.val k).1 := by
  induction k generalizing p x with
  | zero =>
    simp only [buildPath,put,push_eq s,zero]
  | succ k ih =>
    have small := smaller s (show H.top+(k+1) ≤ _ by omega)
    have base := smaller small (Nat.le_add_right H.top (k+1))
    have l := exact_enc (smaller base (h p.val).1)
    have r := exact_enc (smaller base (h p.val).2)
    have fit (v : ℕ) : Bounds.Fits L ((put H v (x.val/2) k).1.top+1) := by
      rw [(put_cost ..).1,Nat.add_assoc]
      exact s
    by_cases b : x.val%2 = 0
    · simp only [buildPath,put,b,ite_true,ih _ _ small,halve_eq,l,push_eq (fit _),r,
        (put_cost ..).1,exact_enc small]
    · simp only [buildPath,put,b,ite_false,ih _ _ small,halve_eq,r,push_eq (fit _),l,
        (put_cost ..).1,exact_enc small]

end Spanning.Memory.Register
