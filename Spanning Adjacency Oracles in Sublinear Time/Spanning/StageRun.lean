import Spanning.StageFill

namespace Spanning.Stage
open Scan Multi Finset Shuffle GeneralRead
variable {n l r j : ℕ} {I : Input n} {m : Mode} {lp : 0 < l}

def fee (n j k x : ℕ) :=
  (n*k+n+x)*(effort j (Nat.clog 2 n)+16)+24*n+6+limit n k x

noncomputable def run (I : Input n) (m : Mode) (lp : 0 < l) (r j : ℕ) (s : SeedAt I l r j) :
    Memory.CPU.Task (Option (Layer n)) :=
  let t := readRanks I lp r j s
  let overhead := t.steps+16*depth I l (2*r*j)+24*n+5
  match t.val with
  | none => ⟨none,overhead⟩
  | some p =>
    let q := createLayer I m l r j p
    ⟨some q.val,overhead+q.steps⟩

theorem depth_cost (I : Input n) (l k j : ℕ) (w : Vertex n → ℕ) :
    depth I l k ≤ n*k+n+cost I l j w := by
  apply Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ (min_le_left _ _)) _)
  rw [cost,prefixCount]
  split
  · simp
  · exact Nat.mul_le_mul_left _ (min_le_left _ _)

theorem run_ok {s : SeedAt I l r j} (h : Obtained I m lp r j s) :
    ∃ p ∈ domain I l, Pass I m l r j p ∧
      (run I m lp r j s).val = some (frame I m l r j p) ∧
      (run I m lp r j s).steps ≤ fee n j (2*r*j) (cost I l j p.2.1) := by
  obtain ⟨p,leg,ok,e⟩ := h
  refine ⟨p,leg,ok,?_⟩
  have a := create_ok leg ok
  dsimp only at a
  have b : (readRanks I lp r j s).steps ≤
      depth I l (2*r*j)*effort j (Nat.clog 2 n)+1 := (rank_steps s (draw I lp (2*r*j))).2
  have u := Nat.mul_le_mul_right (effort j (Nat.clog 2 n)+16) (depth_cost I l (2*r*j) j p.2.1)
  simp only [Nat.mul_add] at u
  simp only [run,e,a.1,fee,Nat.mul_add]
  rw [Nat.mul_comm 16 (depth I l (2*r*j))]
  exact ⟨trivial,by omega⟩

end Spanning.Stage
