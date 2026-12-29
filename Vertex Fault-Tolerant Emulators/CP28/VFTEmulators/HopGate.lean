import VFTEmulators.HopGraph
namespace VFTEmulators.FullHop
open Finset
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 600000
open Pt

abbrev Blocks (D : Net) (x y : Pt) (A B : Finset Pt) :=
  x ≠ y ∧ s(x,y) ∈ G ∧ A.card ≤ 1 ∧ x ∉ A ∧ y ∉ A ∧ x ∈ B ∧ y ∉ B ∧
    ∀ i j : Pt, i ∈ B → j ∉ A → s(i,j) ∈ D → j ∈ B
theorem yes {D : Net} {x y : Pt} {A B : Finset Pt} (g : Blocks D x y A B) :
    (Finder.algorithm3 G D x y 3 1).1 = true := by
  obtain ⟨ne,m,sz,hx,hy,left,right,closed⟩ := g
  apply Finder.lemma_4_3 ⟨ne,m⟩ (by decide) sz hx hy
  have top : ⊤ ≤ cost G D unitW A x y := by
    apply le_dist
    intro n p
    clear hx hy ne m
    induction p with
    | nil => contradiction
    | cons _ link1 tail ih =>
      exact (ih (closed _ _ left tail.start link1.2) right).trans (le_add_left le_rfl)
  intro h1
  exact (ENNReal.natCast_ne_top _) (top_unique (top.trans h1))

def expected (l : List (Pt × Pt)) : State Pt :=
  let h1 := l.map label
  (h1, if s(z,c) ∈ h1 then insert s(b,c) h1.toFinset else h1.toFinset)
def before (i : ℕ) := expected (pre.take i)
theorem start : before 0 = ([],∅) := by decide
theorem finish : before 8 = (initial,H) := by decide
theorem earlier :
    (Finder.algorithm3 G (before 0).2 u a 3 1).1 = true ∧
    (Finder.algorithm3 G (before 1).2 a b 3 1).1 = true ∧
    (Finder.algorithm3 G (before 2).2 b z 3 1).1 = true ∧
    (Finder.algorithm3 G (before 3).2 z c 3 1).1 = true ∧
    (Finder.algorithm3 G (before 4).2 c h 3 1).1 = true ∧
    (Finder.algorithm3 G (before 5).2 h v 3 1).1 = true ∧
    (Finder.algorithm3 G (before 6).2 u z 3 1).1 = true ∧
    (Finder.algorithm3 G (before 7).2 z v 3 1).1 = true :=
  ⟨yes (A:=∅) (B:={u}) (by decide),yes (A:=∅) (B:={u,a}) (by decide),
   yes (A:=∅) (B:={u,a,b}) (by decide),yes (A:=∅) (B:={u,a,b,z}) (by decide),
   yes (A:=∅) (B:={u,a,b,z,c}) (by decide),yes (A:=∅) (B:={u,a,b,z,c,h}) (by decide),
   yes (A:={a}) (B:={u}) (by decide),yes (A:={h}) (B:={u,a,b,z,c}) (by decide)⟩

end
end VFTEmulators.FullHop
