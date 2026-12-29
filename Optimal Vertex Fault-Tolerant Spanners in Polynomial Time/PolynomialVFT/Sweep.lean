import PolynomialVFT.Propagate
namespace PolynomialVFT
open Finset Relation
namespace Propagation
variable {V : Type} [DecidableEq V]


abbrev Matrix (V : Type) := Node V → Row V

/-- One evaluation per source. Each row is written once. Eight extra units
cover source iteration, accessing the row, testing the tail, creating the
singleton seed, scheduling the call and committing the row and counter. -/
def sweep (R : Matrix V) (f : Node V → Row V × ℕ) :
    List (Node V) → Matrix V × ℕ
  | [] => (R,0)
  | x::l =>
    let z := sweep R f l
    let a := f x
    (Function.update z.1 x a.1,z.2 + (a.2 + 8))

theorem lookup (R : Matrix V) (f : Node V → Row V × ℕ) (L : List (Node V))
    {x : Node V} (hx : x ∈ L) : (sweep R f L).1 x = (f x).1 := by
  induction L with
  | nil => contradiction
  | cons y l ih =>
    by_cases he : x = y
    · simp [sweep,he]
    · simp only [sweep,Function.update_of_ne he]
      exact ih ((List.mem_cons.mp hx).resolve_left he)

theorem sweep_sum (R : Matrix V) (f : Node V → Row V × ℕ) (L : List (Node V))
    (hn : L.Nodup) : (sweep R f L).2 = ∑ x ∈ L.toFinset, ((f x).2 + 8) := by
  induction L with
  | nil => simp [sweep]
  | cons y l ih =>
    obtain ⟨hy,hl⟩ := List.nodup_cons.mp hn
    rw [List.toFinset_cons,sum_insert (by simpa using hy),add_comm]
    simp only [sweep,ih hl]

structure State (V : Type) where
  domain : List (Node V)
  adj : Out V
  rows : Matrix V
  clock : ℕ
  paid : ℕ

/-- An identity matrix and empty adjacency lists. Charge four units per
matrix cell for initialization, including the linear row overhead. -/
def start (L : List (Node V)) : State V :=
  ⟨L,fun _ => [],fun x y => decide (x=y),0,4*L.length^2⟩

/-- Four additional units charge the adjacency read, cons and write, and
increment of the insertion count. -/
def push (z : State V) (a : Arc V) : State V :=
  let b := sweep z.rows (fun s => refresh z.adj a z.clock (z.rows s)) z.domain
  ⟨z.domain,extend z.adj a,b.1,z.clock+1,z.paid+b.2+4⟩

def bank (U : Finset (Node V)) (z : State V) :=
  ∑ x ∈ U, 6*potential U z.adj (z.rows x)

structure Valid (z : State V) (U : Finset (Node V)) (A : Finset (Arc V)) (m : ℕ) : Prop where
  enumeration : z.domain.toFinset = U
  simple : z.domain.Nodup
  graph : Graph U A z.adj
  tick : z.clock = m
  exactRows : ∀ s ∈ U, ∀ y, z.rows s y = true ↔ connected A s y
  fuel : ∀ s ∈ U, potential U z.adj (z.rows s) ≤ m
  bound : z.paid + bank U z ≤ 4*U.card^2 + 18*U.card*m

theorem initial (L : List (Node V)) (hl : L.Nodup) :
    Valid (start L) L.toFinset ∅ 0 := by
  refine ⟨rfl,hl,⟨empty_subset _,by simp [start]⟩,rfl,?_,?_,?_⟩
  · intro s _ y
    simp only [start,decide_eq_true_eq]
    constructor
    · rintro rfl
      exact .refl
    · intro hp
      rcases ReflTransGen.cases_tail hp with h | ⟨_,_,he⟩
      · exact h.symm
      · contradiction
  · simp [start,potential]
  · simp [bank,start,potential,List.toFinset_card_of_nodup hl]

variable {U : Finset (Node V)} {A : Finset (Arc V)} {a : Arc V} {z : State V} {m : ℕ}

theorem local_step (h : Valid z U A m) (ha : a ∈ U ×ˢ U) (s : Node V) (hs : s ∈ U) :
    (∀ y, (push z a).rows s y = true ↔ connected (insert a A) s y) ∧
    (refresh z.adj a z.clock (z.rows s)).2 + 6*potential U (push z a).adj ((push z a).rows s) ≤
      6*potential U z.adj (z.rows s) + 6 := by
  have hl : s ∈ z.domain := List.mem_toFinset.mp (h.enumeration.symm ▸ hs)
  simp only [push,lookup _ _ _ hl]
  exact propagation h.graph ha hs (h.exactRows s hs) ((h.fuel s hs).trans h.tick.ge)
end Propagation
end PolynomialVFT
