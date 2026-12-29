import VFTEmulators.PriorityResult
namespace VFTEmulators.Online.Union
open Finset
open scoped ENNReal
noncomputable section
variable {s m : ℕ} {j : Fin s}
abbrev Vertex (s m : ℕ) := Fin s × Node m
abbrev Task (s m : ℕ) := Fin s × Job m

def inside (j : Fin s) (F : Finset (Vertex s m)) :=
  univ.filter fun x => (j,x) ∈ F

def tag (j : Fin s) (P : Finset (Node m)) := P.image (Prod.mk j)

@[simp] theorem mem_inside {F : Finset (Vertex s m)} {x : Node m} :
    x ∈ inside j F ↔ (j,x) ∈ F := by simp [inside]

@[simp] theorem mem_tag {P : Finset (Node m)} {x : Node m} :
    (j,x) ∈ tag j P ↔ x ∈ P := by simp [tag]

@[simp] theorem untag (j : Fin s) (P : Finset (Node m)) : inside j (tag j P) = P := by
  ext
  simp

@[simp] theorem tag_size (j : Fin s) (P : Finset (Node m)) : (tag j P).card = P.card :=
  card_image_of_injective _ (by intro x y e; exact (Prod.mk.inj e).2)

theorem within (j : Fin s) (F : Finset (Vertex s m)) : tag j (inside j F) ⊆ F := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact mem_inside.mp hx

theorem smaller (j : Fin s) (F : Finset (Vertex s m)) : (inside j F).card ≤ F.card :=
  (tag_size j (inside j F)).symm.le.trans (card_le_card (within j F))

/-- At this block, every incident link stays local and agrees with J. -/
def Slice (j : Fin s) (B : Graph (Vertex s m)) (J : Graph (Node m)) :=
  ∀ x k y, s((j,x),(k,y)) ∈ B ↔ j = k ∧ s(x,y) ∈ J

variable {B D : Graph (Vertex s m)} {J K : Graph (Node m)}
  {W : Weight (Vertex s m)} {w : Weight (Node m)} {F : Finset (Vertex s m)}

theorem Slice.adj (h : Slice j B J) (x : Node m) (k : Fin s) (y : Node m) :
    Adj B (j,x) (k,y) ↔ j = k ∧ Adj J x y := by
  simp only [Adj,h x k y,ne_eq,Prod.mk.injEq]
  tauto

theorem Slice.up (h : Slice j B J) (eq : ∀ x y, W (j,x) (j,y) = w x y)
    {x y : Node m} {a : ℝ≥0∞} (p : Route J w (inside j F) x y a) :
    Route B W F (j,x) (j,y) a := by
  induction p with
  | nil hx => exact .nil (by simpa using hx)
  | @cons x y zz len hx e _ ih =>
    rw [← eq]
    exact .cons (by simpa using hx) ((h.adj x j y).mpr ⟨rfl,e⟩) ih

theorem Slice.down (h : Slice j B J) (eq : ∀ x y, W (j,x) (j,y) = w x y)
    {l r : Vertex s m} {a : ℝ≥0∞} (p : Route B W F l r a) (hl : l.1 = j) :
    r.1 = j ∧ Route J w (inside j F) l.2 r.2 a := by
  induction p with
  | @nil x hx =>
    refine ⟨hl,.nil ?_⟩
    simpa [← hl] using hx
  | @cons x y zz len hx e _ ih =>
    obtain ⟨k,x⟩ := x
    obtain ⟨b0,y⟩ := y
    change k = j at hl
    subst k
    obtain ⟨rfl,link⟩ := (h.adj x b0 y).mp e
    obtain ⟨hz,q⟩ := ih rfl
    rw [eq]
    exact ⟨hz,.cons (by simpa using hx) link q⟩

theorem Slice.distance (h : Slice j B J) (eq : ∀ x y, W (j,x) (j,y) = w x y)
    (F : Finset (Vertex s m)) (x y : Node m) :
    dist B W F (j,x) (j,y) = dist J w (inside j F) x y :=
  le_antisymm (le_dist fun _ p => dist_le (h.up eq p))
    (le_dist fun _ p => dist_le (h.down eq p rfl).2)

theorem Slice.reprice (g : Slice j B J) (h : Slice j D K)
    (F : Finset (Vertex s m)) (x y : Node m) :
    cost B D unitW F (j,x) (j,y) = cost J K unitW (inside j F) x y :=
  h.distance (g.distance (fun _ _ => rfl) F) F x y

end
end VFTEmulators.Online.Union
