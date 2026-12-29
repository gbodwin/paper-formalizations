import Init

/- Basic finite directed graphs. Paths are simple. Acyclicity rules out nonempty
closed walks. Vertices can be arbitrary types, including the empty type. -/
set_option autoImplicit false
namespace BBW

variable {V : Type} {E : V → V → Prop} {x y z : V}

inductive Walk (E : V → V → Prop) : V → V → Type where
  | nil (x : V) : Walk E x x
  | cons {x y z : V} (edge : E x y) (tail : Walk E y z) : Walk E x z

def Walk.nodes : {u v : V} → Walk E u v → List V
  | _, _, .nil a => [a]
  | a, _, .cons _ q => a :: q.nodes

def Walk.append : {a b : V} → Walk E a b → Walk E b z → Walk E a z
  | _, _, .nil _, r => r
  | _, _, .cons h q, r => .cons h (q.append r)

theorem Walk.head_mem (p : Walk E x y) : x ∈ p.nodes := by
  cases p <;> simp [nodes]

theorem Walk.prefix (p : Walk E x y) (h : z ∈ p.nodes) : Nonempty (Walk E x z) := by
  induction p with
  | nil a =>
    simp [nodes] at h
    subst z
    exact ⟨.nil _⟩
  | @cons a b c e q ih =>
    rcases List.mem_cons.mp h with h | h
    · subst z
      exact ⟨.nil _⟩
    · obtain ⟨r⟩ := ih h
      exact ⟨.cons e r⟩

theorem Walk.ext (p q : Walk E x y) (h : p.nodes = q.nodes) : p = q := by
  induction p with
  | nil a =>
    cases q with
    | nil => rfl
    | cons _ r => cases r <;> simp [nodes] at h
  | @cons a b c e r ih =>
    cases q with
    | nil => cases r <;> simp [nodes] at h
    | @cons _ d _ f s =>
      have htail := (List.cons.inj h).2
      have hbd : b = d := by
        cases r <;> cases s <;> exact (List.cons.inj htail).1
      subst d
      exact congrArg (Walk.cons e) (ih s htail)

def Acyclic (E : V → V → Prop) : Prop :=
  ∀ ⦃u v : V⦄, E u v → Walk E v u → False

theorem Walk.simple (dag : Acyclic E) (p : Walk E x y) : p.nodes.Nodup := by
  induction p with
  | nil => simp [nodes]
  | cons e q ih =>
    apply List.nodup_cons.mpr
    refine ⟨fun h => ?_, ih⟩
    obtain ⟨r⟩ := q.prefix h
    exact dag e r

theorem monotone_walk (ρ : V → Nat) (inc : ∀ ⦃a b⦄, E a b → ρ a < ρ b)
    (p : Walk E x y) : ρ x ≤ ρ y := by
  induction p with
  | nil => exact Nat.le_refl _
  | cons e _ ih => exact Nat.le_trans (Nat.le_of_lt (inc e)) ih

theorem acyclic_of_rank (ρ : V → Nat) (inc : ∀ ⦃a b⦄, E a b → ρ a < ρ b) :
    Acyclic E :=
  fun _ _ e p => Nat.not_lt_of_le (monotone_walk ρ inc p) (inc e)

abbrev Path (E : V → V → Prop) (x y : V) := {p : Walk E x y // p.nodes.Nodup}

def Walk.cost {R : Type} [Zero R] [Add R] (w : V → V → R) :
    {u v : V} → Walk E u v → R
  | _, _, .nil _ => 0
  | x, _, .cons (y := y) _ q => w x y + q.cost w

end BBW
