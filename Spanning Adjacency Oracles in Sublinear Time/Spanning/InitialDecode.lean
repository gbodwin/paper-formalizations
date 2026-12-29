import Spanning.InitialPass

namespace Spanning.Memory.Register
open Sampling Sampling.Machine Random Bounds CPU
variable {n L R : ℕ}

def loaded (a : Initial n L) (v : Vertex n) := (a v).deg.val

def initialLinks (v : Vertex n) (a : Initial n L) : Chain (Vertex n) :=
  ⟨(enc L n).val,fun i => if h : i-1 < n then (a ⟨i-1,h⟩).item else v,
    fun i => if h : i-1 < n then (a ⟨i-1,h⟩).tail.val else 0⟩

def initialState (v : Vertex n) (a : Initial n L) : Live (Vertex n) :=
  ⟨fun x => (a x).label,
    ⟨initialLinks v a,fun x => (a x).root.val,fun x => (a x).count.val⟩,
    fun _ => Packed.empty v⟩

theorem root_exact (h : Limits n L R) (x : Vertex n) (d : ℕ) :
    (initialCell L x d).root.val = x.val+1 :=
  (wipe_index n (within h).1 x.val x.isLt).2

theorem init_loaded (h : Limits n L R) (I : Input n) (v : Vertex n) (a : Initial n L) :
    let q := (degreePass (List.finRange n) a 0).run I
    loaded q.1.val = I.degree ∧ initialState v q.1.val = blank v ∧
      q.1.steps = 15*n+12 ∧ q.2 = n := by
  rw [pass_complete]
  refine ⟨?_,?_,rfl,rfl⟩
  · funext x
    exact exact_enc (smaller (within h).1 (I.degree_small x).le)
  · have eq : (fun i : ℕ => if p : i-1 < n then
        (initialCell L (⟨i-1,p⟩ : Vertex n) (I.degree ⟨i-1,p⟩)).tail.val else 0) =
        fun _ => 0 := by
      funext i
      split
      · exact zero L
      · rfl
    simp only [initialState,initialLinks,eq,root_exact h,exact_enc (within h).1]
    have c : (fun x : Vertex n => (initialCell L x (I.degree x)).count.val) = fun _ => 1 :=
      funext fun _ => one L
    rw [c]
    rfl

end Spanning.Memory.Register
