import Spanning.KRobust

namespace Spanning.CertRead
open Memory Adjacency Finset
variable {n k : ℕ} {I : Input n} {ds : List (RAM.Local n)}

def guarded (n : ℕ) : Reader n (List (RAM.Local n)) :=
  withMatrix fun ds u v =>
    let q := ask u v ds
    ⟨if ds.isEmpty then true else q.val, q.steps+1⟩

theorem guarded_answers (h : always I k ds) : Answers (guarded n) ds I (robust I ds) := by
  obtain ⟨_,_,⟨H,s,a⟩,_⟩ := h
  rw [robust,response_eq s a]
  split
  · rename_i yes
    have empty := List.isEmpty_iff.mp yes
    subst ds
    refine ⟨?_,?_⟩
    · intro u v
      simp [guarded,withMatrix,Input.adj]
    · intro u v e
      simp [guarded,withMatrix,e]
  · rename_i no
    simpa only [guarded,withMatrix,ite_eq_right no,reader,Answers] using a

theorem guarded_adaptive (h : always I k ds) :
    Adaptive.Works I (robust I ds)
      (Adaptive.pair ((guarded n).ordinary ds I.adj) ((guarded n).promised ds))
      (k*(10*Nat.clog 2 n+13)+4) := by
  have a := guarded_answers h
  refine Adaptive.paired fun u v => ⟨a.1 u v,a.2 u v,?_⟩
  have f := Nat.mul_le_mul_right (10*Nat.clog 2 n+13) h.1
  simp only [guarded,withMatrix,ask_cost]
  constructor <;> omega

theorem no_abort {ε : ℝ} (kp : 1 ≤ k) (g : Good I ε k ds) :
    ((robust I ds).card:ℝ) ≤ k*((1+ε)*n) := by
  obtain ⟨len,_,G,c,s,a⟩ := g
  have live : ¬ ds.isEmpty = true := by
    intro e
    have t := List.isEmpty_iff.mp e
    simp [t] at len
    omega
  rwa [robust,ite_eq_right live,response_eq c.1 a]

end Spanning.CertRead
