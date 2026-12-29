import Spanning.GeneralRead

namespace Spanning.GeneralRead
open Memory.CPU PairSet
variable {n : ℕ} {G : Graph (Vertex n)} {m : Mode}

def every (m : Mode) (u v : Vertex n) (d : ℕ) : List (Layer n) → Memory.CPU.Task Bool
| [] => ⟨false,1⟩
| t::ts => do
  let a ← atLayer m t u v d
  let b ← every m u v d ts
  (⟨a || b,12⟩ : Memory.CPU.Task Bool)

theorem every_cost (m : Mode) (u v : Vertex n) (d : ℕ) (l : List (Layer n)) :
    (every m u v d l).steps = l.length*(20*height n+45)+1 := by
  induction l with
  | nil => simp [every]
  | cons a l ih =>
    simp only [every,seq_steps,layer_cost,ih,List.length_cons,Nat.succ_mul l.length]
    omega

theorem some_layer (m : Mode) (u v : Vertex n) (d : ℕ) (l : List (Layer n)) :
    (every m u v d l).val = true ↔ ∃ q ∈ l, (atLayer m q u v d).val = true := by
  induction l with
  | nil => simp [every]
  | cons a l ih => simp [every,seq_val,ih]

structure Code (n : ℕ) where
  degrees : Vertex n → ℕ
  threshold : ℕ
  layers : List (Layer n)

def Ready (q : Code n) :=
  q.layers.length ≤ Nat.clog 2 n + 1 ∧ ∀ t ∈ q.layers, Valid t

def query (m : Mode) (q : Code n) (u v : Vertex n) : Memory.CPU.Task Bool := do
  let a ← load q.degrees u
  let b ← load q.degrees v
  let d ← (⟨min a b,1⟩ : Memory.CPU.Task ℕ)
  let x ← lt d q.threshold
  let y ← every m u v d q.layers
  (⟨x || y,1⟩ : Memory.CPU.Task Bool)

theorem query_steps (m : Mode) (q : Code n) (ok : Ready q) (u v : Vertex n) :
    (query m q u v).steps ≤ (Nat.clog 2 n+1)*(20*height n+45)+6 := by
  have a := Nat.mul_le_mul_right (20*height n+45) ok.1
  simp only [query,seq_steps,load,lt,every_cost]
  omega

variable {J : Type} [Fintype J] (T : J → Table G m)
    (degree : Vertex n → ℕ) (ell : J → ℕ) (low : ℕ)

noncomputable def compile : Code n :=
  ⟨degree,low,Finset.univ.toList.map (fun i => pack (T i) (ell i))⟩

theorem compile_ready (count : Fintype.card J ≤ Nat.clog 2 n + 1) (small : ∀ i, ell i ≤ n) :
    Ready (compile T degree ell low) := by
  refine ⟨by simpa [compile] using count,?_⟩
  intro q h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact pack_valid _ _ (small i)

theorem compile_eq (u v : Vertex n) :
    (query m (compile T degree ell low) u v).val = true ↔
      min (degree u) (degree v) < low ∨ ∃ i, (T i).accepts degree (ell i) (key u v) = true := by
  simp only [query,seq_val,load,lt,compile,Bool.or_eq_true,some_layer]
  simp [layer_eq]

end Spanning.GeneralRead
