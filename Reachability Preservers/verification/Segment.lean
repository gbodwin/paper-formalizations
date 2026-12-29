import Unroll

/- A reachable step on the actual torus where the distance to the finite
segment L fails as a general one-step potential. -/
namespace ReachabilityPreservers.Torus.Example
open Finset

noncomputable section

def c : Vec := (8,5)
def d : Vec := (6,8)
def C : Finset Vec := {c,d}
def p : Label := ((20,20),c)
def left : Label := ((30,4),c)
def right : Label := ((15,28),c)
def u : Label := ((10,36),c)
def alt : Label := ((10,36),d)
def seed : Finset Label := {left,right}

theorem admissible : Data 61 81 2 10 C := by
  refine ⟨by decide,by decide,by decide,by decide,?_,?_⟩
  · intro x m
    simp [C] at m
    rcases m with rfl|rfl <;> constructor <;> decide
  · intro x m y n ne
    simp [C] at m n
    rcases m with rfl|rfl <;> rcases n with rfl|rfl <;> first | exact (ne rfl).elim | decide

theorem inside {h w : ℕ} {A : Finset Vec} (x : Label)
    (m : 0 ≤ x.1.1 ∧ x.1.1 < h) (n : 0 ≤ x.1.2 ∧ x.1.2 < w) (k : x.2 ∈ A) :
    x ∈ paths h w A :=
  mem_product.mpr ⟨mem_product.mpr ⟨mem_coord.mpr m,mem_coord.mpr n⟩,k⟩

theorem hop {h w r : ℕ} {A : Finset Vec} (D : Partition h w r A)
    {x y : Label} (m : x ∈ paths h w A) (n : y ∈ paths h w A) (eq : x.1 = y.1) :
    Walk (edges D 2) (src (D.owner x)) [grid x.1 0,grid (move h w y.1 y.2) 1]
        (grid (move h w y.1 y.2) 1) := by
  rw [Walk,Walk,Walk,eq]
  refine ⟨mem_union_left _ (mem_image.mpr ⟨x,m,by rw [eq]⟩),mem_union_right _
    (mem_image.mpr ⟨(y,0),mem_product.mpr ⟨n,by simp⟩,rfl⟩),rfl⟩

attribute [local irreducible] paths edges

theorem seed_ok : seed ⊆ paths 61 81 C := by
  intro x m
  simp [seed] at m
  rcases m with rfl|rfl <;> apply inside <;> decide

theorem packed : (seed : Set Label).PairwiseDisjoint (block 61 81 10) := by
  intro a m b n ne
  change a ∈ seed at m
  change b ∈ seed at n
  simp [seed] at m n
  rcases m with rfl|rfl <;> rcases n with rfl|rfl <;> first | exact (ne rfl).elim | decide

theorem p_ok : p ∈ paths 61 81 C :=
  by apply inside <;> decide

theorem u_ok : u ∈ paths 61 81 C :=
  by apply inside <;> decide

theorem ownership (D : Partition 61 81 10 C) (incl : seed ⊆ D.centers) :
    D.owner p = right ∧ D.owner u = right := by
  have a := incl (show left ∈ seed by decide)
  have b := incl (show right ∈ seed by decide)
  refine ⟨?_,D.stays _ b _ (by decide)⟩
  have g := D.maps _ p_ok
  have fix := D.stays _ g _ (block_self (D.sub g))
  obtain ⟨i,lo,hi,t⟩ := offset p_ok (D.meets _ p_ok)
  have z : D.owner p = shift 61 81 p (-i) := by
    conv => rhs;rw [t,shift_add,add_neg_cancel,shift_zero (D.sub g)]
  rw [show span 81 10 = 2 by decide] at lo hi
  rcases (show i = -1 ∨ i = 0 ∨ i = 1 by omega) with rfl|rfl|rfl
  · rw [z];decide
  · have e : D.owner p = p := z.trans (by decide)
    rw [e] at g
    have f := D.stays p g right (by decide)
    rw [D.stays right b right (by decide)] at f
    exact (show right ≠ p by decide) f |>.elim
  · have e : D.owner p ∈ block 61 81 10 left := by rw [z];decide
    rw [D.stays left a _ e] at fix
    exact (show left ≠ shift 61 81 p (-1) by decide) (fix.trans z) |>.elim

theorem reachable_step :
    ∃ D : Partition 61 81 10 C, D.owner p = D.owner u ∧
      Walk (edges D 2) (src (D.owner p)) [grid (10,36) 0,grid (16,44) 1] (grid (16,44) 1) ∧
      (∀ L, Walk (edges D 2) (src (D.owner p)) L (grid (finish 61 81 2 p) 2) ↔
        L = extended 61 81 2 p) := by
  obtain ⟨D,j⟩ := extend seed_ok packed
  obtain ⟨x,y⟩ := ownership D j
  have e := x.trans y.symm
  refine ⟨D,e,?_,lemma_five D admissible p_ok⟩
  rw [e]
  have z : alt ∈ paths 61 81 C := by apply inside <;> decide
  exact hop D u_ok z rfl

/-- The segment is v+t(-5,8). The first point is on it at t=2.
Every point of the segment is at squared distance at least 449/5
from the next grid point, while the claimed squared bound is 89. -/
theorem clipped {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] :
    (16*(89 : K)*2^2 ≤ 81^2 ∧ ((20-5*(2 : K),20+8*2) : K × K) = (10,36)) ∧
    (∀ t : K, 16*89*t^2 ≤ 81^2 →
      449 ≤ 5*((16-(20-5*t))^2 + (44-(20+8*t))^2)) ∧
    5*(89 : K) < 449 := by
  refine ⟨⟨by norm_num,by ext <;> norm_num⟩,?_,by norm_num⟩
  intro t m
  have h : 20*t ≤ 43 := by nlinarith
  nlinarith [sq_nonneg (2-t)]

theorem parameters :
    3*2*10 < 61 ∧ ¬ (4*2*10 < 61) ∧
    norm c = 89 ∧ dot c d = 88 ∧ norm d = 100 ∧
    move 61 81 u.1 d = (16,44) ∧ plus p.1 (perp c 2) = u.1 := by decide

end
end ReachabilityPreservers.Torus.Example
