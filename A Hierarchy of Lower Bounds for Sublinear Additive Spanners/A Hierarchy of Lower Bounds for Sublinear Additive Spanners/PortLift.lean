import PortQueries
set_option autoImplicit false
open Hierarchy Hierarchy.Hop Hierarchy.Hop.Weighted Modular21
open scoped Classical
noncomputable section
namespace Ports
open Layout Modular
variable {W P Q : Type} {K l : ℕ} {B : Box W P K} (R : Data B l Q)
  (F : Alphabet l) [NeZero F.modulus] (hl : 2 ≤ l) [Inhabited W] (π : Letter F ≃ P)

def name (j : Site F) := Nat.pair (num j) 0

include R in
theorem tagK (v : (layout F π).Vert W) :
    (nextBox F π B hl).cells.tag K v = name F ((layout F π).idx v) := by
  change (if K ≤ K then Nat.pair _ (B.cells.tag K ((layout F π).loc v)) else 0) = _
  rw [ite_eq_left le_rfl,R.zero];rfl

theorem tagInner {d : ℕ} (h : d < K) {i : Site F} (u : (layout F π).inner i) (w : W) :
    (nextBox F π B hl).cells.tag d ((layout F π).put i w) = Nat.pair (num i) (B.cells.tag d w) := by
  change (if d ≤ K then Nat.pair _ (B.cells.tag d ((layout F π).loc ((layout F π).put i w))) else 0) = _
  rw [ite_eq_left h.le,(layout F π).put_in u];rfl

theorem liftLink {d a b : ℕ} (h : d < K) {i : Site F} (u : (layout F π).inner i)
    (e : a=b ∨ B.cells.Link d a b) :
    Nat.pair (num i) a = Nat.pair (num i) b ∨
      (nextBox F π B hl).cells.Link d (Nat.pair (num i) a) (Nat.pair (num i) b) := by
  rcases e with rfl|⟨_,x,y,g,rfl,rfl⟩
  · exact .inl rfl
  rw [← tagInner F hl π h u,← tagInner F hl π h u]
  apply neighbours
  rcases g with g|g <;> cases s : side ((layout F π).row i)
  · exact .inr (Edge.reversed u s g)
  · exact .inl (Edge.normal u s g)
  · exact .inl (Edge.reversed u s g)
  exact .inr (Edge.normal u s g)

theorem upperLink (q : Next F Q) {i j : ℕ} (u : i ≤ 2*l) (v : j ≤ 2*l)
    (s : j ≤ i+1) (t : i ≤ j+1) :
    let a := name F (walk F π R.ask q i)
    let b := name F (walk F π R.ask q j)
    a=b ∨ (nextBox F π B hl).cells.Link K a b := by
  let C := (nextBox F π B hl).cells
  let z := fun i => name F (walk F π R.ask q i)
  refine near (S:= fun i j => z i = z j ∨ C.Link K (z i) (z j))
    (fun _ _ => swap C K _ _) (fun _ => .inl rfl) ?_ u v s t
  intro i h
  have e := neighbours (nextBox F π B hl).cells K _ _ (.inl (cross B F hl π R.toRoutes q h))
  simp only [tagK R] at e
  exact e

omit [NeZero F.modulus] [Inhabited W] in
def hits (q : Next F Q) (d a : ℕ) :=
  if d<K then ∃ i, 0 < i ∧ i<2*l ∧ ∃ b, R.table.hit q.2 d b ∧
    a=Nat.pair (num (walk F π R.ask q i)) b
  else if d=K then ∃ i ≤ 2*l, a=name F (walk F π R.ask q i) else a=0

omit [NeZero F.modulus] [Inhabited W] in
def read (c : Code) (b : Bool) : ℕ :=
  if g : ∃ r, R.table.code r (K-1) = c then (π.symm (R.ask (Classical.choose g) b)).val.val else 0

omit [NeZero F.modulus] [Inhabited W] in
theorem read_eq (q : Q) (b : Bool) : read R F π (R.table.code q (K-1)) b =
    (π.symm (R.ask q b)).val.val := by
  have h : ∃ r, R.table.code r (K-1) = R.table.code q (K-1) := ⟨q,rfl⟩
  rw [read,dite_eq_left h,R.table.outer _ _ (Classical.choose_spec h)]
end Ports
end
