import Spanning.SingleExtend

namespace Spanning.Memory.Single
open Sampling Sampling.Machine Random Bounds CPU Register Finset
variable {n L R b f : ℕ} {I : Input n} {M : Machine n} {a : Live (Vertex n)}
  {H : RAM.Heap} {B : Banks n L} {s : State (Vertex n)}

def stageOut (B : Banks n L) (a : Live (Vertex n)) (I : Input n) (b j : ℕ)
    (x : Coins j L) := (run B a I b j x).1

def Emits (B : Banks n L) (a : Live (Vertex n)) (I : Input n) (b : ℕ)
    (x : Stream (L+L)) (e : Edge n) :=
  ∃ j, stageOut B a I b j (read x j (depth j)) = some e

theorem stable (h : Limits n L R) (z : Safe a H b L f) (stage : b < L)
    (r : Register.Represents a.index B) (m : Models a M.store) (I : Input n)
    (x : Stream (L+L)) {j k : ℕ} (le : j ≤ k) {e : Edge n}
    (out : stageOut B a I b j (read x j (depth j)) = some e) :
    stageOut B a I b k (read x k (depth k)) = some e := by
  simp only [stageOut,run_eq h z stage r,outcome m] at out ⊢
  exact grows_fixed (grows_source I M b L le) le (by unfold depth budget;omega) x out

theorem unique (h : Limits n L R) (z : Safe a H b L f) (stage : b < L)
    (r : Register.Represents a.index B) (m : Models a M.store) (I : Input n)
    (x : Stream (L+L)) {e g : Edge n} (one : Emits B a I b x e)
    (two : Emits B a I b x g) : e = g := by
  obtain ⟨j,p⟩ := one
  obtain ⟨k,q⟩ := two
  exact Option.some.inj ((stable h z stage r m I x (le_max_left j k) p).symm.trans
    (stable h z stage r m I x (le_max_right j k) q))

def prob (B : Banks n L) (a : Live (Vertex n)) (I : Input n) (b j : ℕ) (S : Finset (Edge n)) :=
  average fun x : Coins j L =>
    successValue (fun e => if e ∈ S then 1 else 0) (stageOut B a I b j x)

/-- For every set of edges the mass of its finite-prefix events has
the uniform limit, with an explicit modulus. -/
theorem exact_uniform (h : Limits n L R) (z : Safe a H b L f) (stage : b < L)
    (r : Register.Represents a.index B) (m : Models a M.store) (v : Machine.Valid M I s b)
    (live : (State.pool I.graph s b).Nonempty) (S : Finset (Edge n))
    (k : ℕ) (hk : 0 < k) (j : ℕ) (hj : 42*k ≤ j) :
    let E := State.pool I.graph s b
    let p := ((E ∩ S).card : ℚ)/E.card
    p-1/(k:ℚ) ≤ prob B a I b j S ∧ prob B a I b j S ≤ p+1/(k:ℚ) := by
  intro E p
  have t := uniform_limit h z stage r m v live k hk j hj
    (fun e => if e ∈ S then 1 else 0) (by intro e;split <;> norm_num)
  have c : (∑ e ∈ E, if e ∈ S then (1:ℚ) else 0) = ((E ∩ S).card:ℚ) := by
    rw [← sum_filter,filter_mem_eq_inter]
    simp
  unfold E at c
  dsimp only at t
  rw [c] at t
  exact t

end Spanning.Memory.Single
