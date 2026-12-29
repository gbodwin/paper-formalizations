import Spanning.GeneralUnion

namespace Spanning.GeneralRead
open Memory.CPU PairSet Multi Color Scan
variable {n : ℕ}

def edgeOnly (m : Mode) (q : Option (Code n)) (u v : Vertex n) : Memory.CPU.Task Bool := do
  jump
  match q with
  | none => pure true
  | some a => query m a u v

def full (m : Mode) (q : Option (Code n)) (I : Input n) (u v : Vertex n) : Memory.CPU.Task Bool := do
  let b ← edgeOnly m q u v
  (⟨I.adj u v && b,2⟩ : Memory.CPU.Task Bool)

def Checks (m : Mode) (I : Input n) (q : Option (Code n)) (H : Graph (Vertex n)) :=
  (∀ c, q = some c → Ready c) ∧ ∀ u v,
    ((full m q I u v).val = true ↔ key u v ∈ H) ∧
    (key u v ∈ I.graph → ((edgeOnly m q u v).val = true ↔ key u v ∈ H)) ∧
    (edgeOnly m q u v).steps ≤ (Nat.clog 2 n+1)*(20*height n+45)+7 ∧
    (full m q I u v).steps = (edgeOnly m q u v).steps+2

theorem verified (m : Mode) (I : Input n) (q : Option (Code n)) (H : Graph (Vertex n))
    (r : ∀ c, q = some c → Ready c)
    (g : ∀ u v, (full m q I u v).val = true ↔ key u v ∈ H) : Checks m I q H := by
  refine ⟨r,fun u v => ⟨g u v,fun h => ?_,?_,rfl⟩⟩
  · rw [← g]
    simp [full,seq_val,Input.adj,h]
  · cases q with
    | none =>
      change 1+0 ≤ _
      omega
    | some c =>
      have z := query_steps m c (r c rfl) u v
      change 1+(query m c u v).steps ≤ _
      omega

theorem degree_order (d : Vertex n → ℕ) (u v : Vertex n) :
    min (d u) (d v) = min (d (key u v).1) (d (key u v).2) := by
  rcases le_total u v with h|h
  · rw [key,min_eq_left h,max_eq_right h]
  · rw [key,min_eq_right h,max_eq_left h]
    exact min_comm ..

theorem decodes_union {J : Type} [Fintype J] (I : Input n) (m : Mode)
    (T : J → Table I.graph m) (degree : Vertex n → ℕ) (ell : J → ℕ) (low : ℕ)
    (count : Fintype.card J ≤ Nat.clog 2 n + 1) (small : ∀ i, ell i ≤ n) :
    Checks m I (some (compile T degree ell low)) (Table.unionGraph T degree ell low) := by
  apply verified
  · intro c h
    cases h
    exact compile_ready _ _ _ _ count small
  intro u v
  change (I.adj u v && (query m (compile T degree ell low) u v).val) = true ↔ _
  rw [Bool.and_eq_true,Input.adj,decide_eq_true_eq,compile_eq,degree_order,Table.unionGraph,
    Finset.mem_filter]

open Classical in
noncomputable def create (G : Graph (Vertex n)) (hn : 2 ≤ n) (m : Mode) (r : ℕ)
    (o : Axis G (base m n) → Rows n) (z : Axis G (base m n) → Choices n) : Option (Code n) :=
  let l := ellAt G (base m n)
  if shortcut G m then none else some (compile
    (fun i => single G (o i) m (l i) r (100*Nat.clog 2 n) (z i)) (deg G) l (delta G hn (base m n)))

theorem decode_general (I : Input n) (hn : 2 ≤ n) (m : Mode) (r : ℕ)
    (o : Axis I.graph (base m n) → Rows n) (z : Axis I.graph (base m n) → Choices n) :
    Checks m I (create I.graph hn m r o z) (answerAt I.graph hn m r o z) := by
  unfold create answerAt
  dsimp only
  split
  · apply verified _ _ _ _ (by simp)
    intro u v
    change (I.adj u v && true) = true ↔ _
    simp [Input.adj]
  · exact decodes_union I m _ _ _ _ (axis_count _ _) bounded

end Spanning.GeneralRead
