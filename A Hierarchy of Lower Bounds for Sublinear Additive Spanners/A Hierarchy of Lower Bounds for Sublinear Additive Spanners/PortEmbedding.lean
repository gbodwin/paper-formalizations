import PortTable
set_option autoImplicit false
open Hierarchy.Hop Hierarchy.Hop.Weighted
open scoped Classical
noncomputable section
namespace Ports
variable {W V Q U : Type} {K M l d N T : ℕ} {G : Weighted W} {J : Weighted V}
  {A : G.Cells K} {C : J.Cells M} {P : A.Queries l Q} {D : C.Queries l U}
  {q : Q} {r : U} {x y : W} {s : Bool}

/-- The phase bound throughout each parent cell is needed when
the next occurrence reads the entire rail backwards. -/
def Bounded (R : Rail P q d N T x y) := (∀ a, R.phase a ≤ N) ∧ A.tag (d+1) y = A.tag (d+1) x

inductive Chain (P : A.Queries l Q) (q : Q) : ℕ → W → W → Prop
  | leaf {u v : W} (R : Rail P q 0 l 1 u v) : Bounded R → Chain P q 1 u v
  | node {u v : W} {k : ℕ} : 0 < k →
      (R : Rail P q k (2*l) ((2*l-1)^k) u v) → Bounded R →
      (∀ i, 0 < i → i < 2*l → Chain P q k (R.entry i) (R.exit i)) →
      Chain P q (k+1) u v

theorem Chain.spine (h : Chain P q d x y) : Spine P q d x y := by
  induction h with
  | leaf R => exact .leaf R
  | node h R _ _ ih => exact .node h R ih

def turn (s : Bool) {α : Type} (a b : α) := if s then a else b

structure Copy (P : A.Queries l Q) (q : Q) (D : C.Queries l U) (r : U) (s : Bool) where
  put : W → V
  key : ℕ → ℕ
  unpack : ℕ → ℕ
  back : ∀ i, unpack (key i) = i
  tag : ∀ d ≤ K, ∀ w, C.tag d (put w) = key (A.tag d w)
  marked : ∀ d < K, ∀ i, P.hit q d i → D.hit r d (key i)
  edge : ∀ u v, G.edge u v → J.edge (put (turn s u v)) (put (turn s v u))
  pull : ∀ d < K, ∀ x u v, J.edge u v → C.tag (d+1) u = key (A.tag (d+1) x) →
    C.tag (d+1) v = key (A.tag (d+1) x) →
    ∃ a b, G.edge a b ∧ A.tag (d+1) a = A.tag (d+1) x ∧ A.tag (d+1) b = A.tag (d+1) x ∧
      C.tag d u = key (A.tag d (turn s a b)) ∧ C.tag d v = key (A.tag d (turn s b a)) ∧
      G.level b-G.level a ≤ J.level v-J.level u

namespace Copy
variable (E : Copy P q D r s) (h : d<K)
include h in
theorem project {a b : ℕ} (p : Forward C d (E.key (A.tag (d+1) x)) a b) :
    (a=E.key (E.unpack a) → b=E.key (E.unpack b)) ∧
    Forward A d (A.tag (d+1) x) (E.unpack (turn s a b)) (E.unpack (turn s b a)) := by
  induction p with
  | refl => exact ⟨id,.refl _⟩
  | step e i j =>
    obtain ⟨a,b,g,u,v,w,z,_⟩ := E.pull d h x _ _ e i j
    refine ⟨fun _ => by rw [z,E.back],?_⟩
    rw [w,z]
    cases s <;> simp only [turn,ite_true,Bool.false_eq_true,ite_false,E.back] <;> exact .step g u v
  | trans _ _ i j =>
    refine ⟨j.1 ∘ i.1,?_⟩
    cases s
    · exact .trans j.2 i.2
    exact .trans i.2 j.2

theorem orient {a b : W} (p : G.Path a b 0) : J.Path (E.put (turn s a b)) (E.put (turn s b a)) 0 := by
  have go {a b : W} {n : ℕ} (w : G.Path a b n) (z : n=0) :
      J.Path (E.put (turn s a b)) (E.put (turn s b a)) 0 := by
    induction w with
    | nil => exact .nil _
    | up e => exact .up (E.edge _ _ e)
    | down e => have := G.up _ _ e;omega
    | join _ _ u v =>
      cases s
      · exact .join (v (by omega)) (u (by omega))
      exact .join (u (by omega)) (v (by omega))
  exact go p rfl
end Copy
end Ports
end
