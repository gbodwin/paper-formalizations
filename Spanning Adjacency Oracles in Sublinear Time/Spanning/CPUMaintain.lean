import Spanning.StepMerge
import Spanning.CPUTrie

namespace Spanning.Memory.CPU
open Sampling
variable {n L : ℕ}

def bitAt (b : ℕ) : Task ℕ := ⟨2^b,1⟩

def rebuild (L : ℕ) (a : Live (Vertex n)) (d : Vertex n → ℕ)
    (o : Machine.Order n) (b : ℕ) : Task (Live (Vertex n)) := do
  let low ← bitAt b
  let high ← add low low
  let t ← fillLoop L a o.base d low high o.listed
  pure {a with index := t}

theorem rebuild_spec (a : Live (Vertex n)) (d : Vertex n → ℕ)
    (o : Machine.Order n) (b : ℕ) (small : ∀ x, d x < 2^L) (hn : 2 ≤ n) :
    (rebuild L a d o b).val = refill a o.base d b o.listed ∧
    (rebuild L a d o b).steps ≤ 2*n*(12*L+19)+2 := by
  obtain ⟨eq,c⟩ := fill_cost a o d small b hn
  have t : 2^b+2^b = 2^(b+1) := by rw [pow_succ]; omega
  simp only [rebuild,seq_val,seq_steps,bitAt,add,t,eq,ret_val,ret_steps]
  exact ⟨rfl,by omega⟩

def maintain (L : ℕ) (a : Live (Vertex n)) (d : Vertex n → ℕ)
    (o : Machine.Order n) (b : ℕ) (H : RAM.Heap) (e : Option (Edge n)) :
    Task (Live (Vertex n) × RAM.Heap) := do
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
    let t ← install H (height n) x
    pure (z,t)

theorem maintain_spec (a : Live (Vertex n)) (d : Vertex n → ℕ)
    (o : Machine.Order n) (b : ℕ) (H : RAM.Heap) (e : Option (Edge n))
    (small : ∀ x, d x < 2^L) (hn : 2 ≤ n) :
    let z := maintain L a d o b H e
    z.val = ((commit a d o b e).1,RAM.update H e) ∧
    z.steps ≤ ((commit a d o b e).2+1)*(12*L+32) := by
  cases e with
  | none =>
    obtain ⟨eq,c⟩ := rebuild_spec a d o (b+1) small hn
    simp only [maintain,seq_val,seq_steps,ret_val,ret_steps,jump,add,commit,RAM.update,eq]
    exact ⟨trivial,by nlinarith⟩
  | some x =>
    obtain ⟨f,u⟩ := combine_spec a d small b x
    obtain ⟨g,w⟩ := install_spec H x
    have t : 2^b+2^b = 2^(b+1) := by rw [pow_succ]; omega
    simp only [maintain,seq_val,seq_steps,ret_val,ret_steps,jump,add,bitAt,t,commit,f,g]
    exact ⟨trivial,by nlinarith⟩

end Spanning.Memory.CPU
