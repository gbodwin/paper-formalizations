import Spanning.ClearBanks

namespace Spanning.Memory.Register
open Sampling Sampling.Machine Random Bounds CPU
variable {n L R : ℕ}

/-- Six arrays addressed by the same vertex. The initial chain cell
for x is at pointer x+1, represented here by its zero-based index x. -/
structure RowStart (n L : ℕ) where
  deg : W L
  label : Vertex n
  root : W L
  count : W L
  item : Vertex n
  tail : W L

abbrev Initial (n L : ℕ) := Vertex n → RowStart n L

def initialCell (L : ℕ) (x : Vertex n) (d : ℕ) : RowStart n L :=
  ⟨enc L d,x,plus (enc L x.val) (enc L 1),enc L 1,x,enc L 0⟩

/-- The charge includes one degree probe, six cell stores, the pointer
increment, loop increment, comparison, jump and four administrative
operations. The terminal charge covers fixed setup and loop exit. -/
def degreePass : (xs : List (Vertex n)) → Initial n L → ℕ → Tree n (CPU.Task (Initial n L)) xs.length
| [], a, c => .done ⟨a,c+12⟩
| x::xs, a, c => .call (.degree x) fun d =>
  degreePass xs (Function.update a x (initialCell L x d)) (c+15)

theorem degree_pass (I : Input n) (xs : List (Vertex n)) (a : Initial n L) (c : ℕ)
    (done : ∀ v, v ∉ xs → a v = initialCell L v (I.degree v)) :
    (degreePass xs a c).run I =
      (CPU.Task.mk (fun v => initialCell L v (I.degree v)) (c+15*xs.length+12),xs.length) := by
  induction xs generalizing a c with
  | nil =>
    have e : a = fun v => initialCell L v (I.degree v) := funext fun v => done v (by simp)
    rw [degreePass,e]
    simp [Tree.run]
  | cons x xs ih =>
    rw [degreePass,Tree.run,ih]
    · simp only [List.length_cons]
      rw [show c+15+15*xs.length+12 = c+15*(xs.length+1)+12 by omega]
    · intro v hv
      by_cases e : v = x
      · subst v; rw [Function.update_self];rfl
      · rw [Function.update_of_ne e]
        exact done v (by simp [e,hv])

theorem pass_complete (I : Input n) (a : Initial n L) :
    (degreePass (List.finRange n) a 0).run I =
      (CPU.Task.mk (fun v => initialCell L v (I.degree v)) (15*n+12),n) := by
  rw [degree_pass I _ _ _ (by simp),List.length_finRange,zero_add]

end Spanning.Memory.Register
