import Program
namespace Steal.Code

/-! A deterministic two-way infinite tape. None denotes blank. Left side is
    nearest first, right begins at the head. The stored interval never shrinks
    past a visited cell. The machine's finite control has two kinds of halt. -/
abbrev Sym := Option Bool
abbrev Bits := List Bool
abbrev Lang := Bits → Prop
structure Tape where
  left : List Sym
  right : List Sym
def Tape.get (t : Tape) : Sym := t.right.headD none
def Tape.write (t : Tape) (b : Sym) (dir : Option Bool) : Tape :=
  match dir with
  | none => ⟨t.left,b :: t.right.tail⟩
  | some true => ⟨b :: t.left,t.right.tail⟩
  | some false => ⟨t.left.tail,t.left.headD none :: b :: t.right.tail⟩
structure TM where
  states : Nat
  initial : Fin states
  action : Fin states → Sym → Bool ⊕ (Fin states × Sym × Option Bool)
abbrev Config (M : TM) := Fin M.states × Tape
def TM.run (M : TM) (x : Bits) : Nat → Config M
| 0 => (M.initial,⟨[],x.map some⟩)
| k+1 =>
  let (q,t) := M.run x k
  match M.action q t.get with
  | .inl _ => (q,t)
  | .inr (p,b,d) => (p,t.write b d)
def TM.halt (M : TM) (x : Bits) (k : Nat) (v : Bool) :=
  let (q,t) := M.run x k
  M.action q t.get = Sum.inl v

def PSPACE (L : Lang) := ∃ M : TM, ∃ p : Poly, ∀ x, ∃ k v,
  M.halt x k v ∧ (v = true ↔ L x) ∧
  ∀ i, i ≤ k → let t := (M.run x i).2
               t.left.length + t.right.length ≤ p.atN x.length

def Table.bits (a : Table) : Bits := List.replicate a.n true ++ false ::
  (List.finRange a.n).flatMap fun i => (List.finRange a.n).flatMap fun j =>
    [a.data i j == 1, a.data i j == 2]
def TM.outputs (M : TM) (p : Poly) (x : Bits) (a : Table) :=
  ∃ k, k ≤ p.atN x.length ∧ M.halt x k true ∧
    (((M.run x k).2.right).take a.bits.length = a.bits.map some) ∧
    a.n ≤ p.atN x.length

/-- A many-one source reduction, with the usual polynomial time clock. -/
def DecisionHard {S : Type} (table : S → Table) (yes : S → Prop) :=
  ∀ L, PSPACE L → ∃ M : TM, ∃ p : Poly, ∀ x, ∃ s,
    M.outputs p x (table s) ∧ (yes s ↔ L x)

/-- A promised search problem on named finite inputs, encoded as streams of
    words. The answer is the name of an element in the printed universe. -/
structure Search where
  Query : Type 1
  render : Query → List Nat
  answers : Query → List Nat → Prop

def Poly.subst : Poly → Poly → Poly
| .c n, _ => .c n
| .var, r => r
| .add p q, r => .add (p.subst r) (q.subst r)
| .mul p q, r => .mul (p.subst r) (q.subst r)

theorem substitute (r q : Poly) (m n : Nat) (h : m ≤ r.atN n) :
    q.atN m ≤ (q.subst r).atN n := by
  induction q with
  | c => exact Nat.le_refl _
  | var => exact h
  | add _ _ ih jh => exact Nat.add_le_add ih jh
  | mul _ _ ih jh => exact Nat.mul_le_mul ih jh

/-- The fixed postprocessor is a bounded-loop word transducer, followed by
    one oracle call. The only decoding operation is a zero-tag test. -/
def SearchHard (P : Search) :=
  ∀ L, PSPACE L → ∃ M : TM, ∃ clock : Poly, ∃ g : Prog, ∃ budget : Poly, ∀ x,
  ∃ a : Table, ∃ q : P.Query,
    M.outputs clock x a ∧
    g.run a [] = P.render q ∧
    clock.atN x.length + g.time a [] + 1 ≤ budget.atN x.length ∧
    (∃ y, P.answers q y) ∧
    ∀ y, P.answers q y → (y.headD 0 ≠ 0 ↔ L x)

theorem transfer {S : Type} {table : S → Table} {yes : S → Prop} (P : Search)
    (source : DecisionHard table yes) (g : Prog) (target : S → P.Query)
    (generate : ∀ s, g.run (table s) [] = P.render (target s))
    (existsMove : ∀ s, ∃ y, P.answers (target s) y)
    (decode : ∀ s y, P.answers (target s) y → (y.headD 0 ≠ 0 ↔ yes s)) :
    SearchHard P := by
  intro L h
  obtain ⟨M,p,m⟩ := source L h
  refine ⟨M,p,g,.add (.add p (g.bound.subst p)) (.c 1),?_⟩
  intro x
  obtain ⟨s,z,e⟩ := m x
  refine ⟨_,target s,z,generate s,?_,existsMove s,fun y hy => (decode s y hy).trans e⟩
  obtain ⟨_,_,_,_,b⟩ := z
  exact Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.le_trans (polynomial g _ _) (substitute p g.bound _ _ b)) _) 1

end Steal.Code
