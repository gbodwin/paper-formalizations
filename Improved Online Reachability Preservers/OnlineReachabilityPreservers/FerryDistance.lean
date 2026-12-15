import OnlineReachabilityPreservers.FerryCharge

/-! Assign a distance to every incidence and separate each pair of consecutive cuts. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Separator.Ferry
open Finset
variable {n p H : ℕ} {S T E : Finset (Point n p)} {u v : Label n p → ℕ}
  {i : Label n p} {x : Point n p}

def dist (S : Finset (Point n p)) (v : Label n p → ℕ) (x : Point n p) :=
  if x ∈ S then 0 else min (v (.inl x.2)) (v (.inr x.1)) + 1

theorem span (h : Levels (Touch S) (Touch T) (Along E) H u v)
    (m : x ∈ E) (a : Uses i x) : u i ≤ dist S v x ∧ dist S v x ≤ v i + 1 := by
  unfold dist
  split
  · rename_i z
    rw [h.source i ⟨x,z,a⟩]
    omega
  have r := h.near (.inl x.2) i ⟨x,m,Or.inl rfl,a⟩
  have s := h.near (.inr x.1) i ⟨x,m,Or.inr rfl,a⟩
  constructor
  · omega
  rcases a with rfl|rfl <;> omega

def ball (E S : Finset (Point n p)) (v : Label n p → ℕ) (r : ℕ) :=
  E.filter fun x => dist S v x ≤ r

theorem inside {r : ℕ} (sl : S ⊆ E) : S ⊆ ball E S v r :=
  fun x m => mem_filter.mpr ⟨sl m,by simp [dist,m]⟩

theorem outside (h : Levels (Touch S) (Touch T) (Along E) H u v)
    (tr : T ⊆ E) (apart : Disjoint S T) {r} (small : r ≤ H) :
    T ⊆ E \ ball E S v r := by
  intro x m
  refine mem_sdiff.mpr ⟨tr m,fun c => ?_⟩
  have ne := disjoint_left.mp apart.symm m
  have l := h.sink (.inl x.2) ⟨x,m,Or.inl rfl⟩
  have j := h.sink (.inr x.1) ⟨x,m,Or.inr rfl⟩
  have := (mem_filter.mp c).2
  simp [dist,ne,l,j] at this
  omega

theorem shared {α : Type*} [Fintype α] [DecidableEq α]
    (h : Levels (Touch S) (Touch T) (Along E) H u v)
    (proj : Point n p → α) (tag : α → Label n p) (use : ∀ x, Uses (tag (proj x)) x)
    (r : ℕ) : (ball E S v r).image proj ∩ (E \ ball E S v (r+1)).image proj ⊆
      delays tag u v r := by
  intro j hj
  obtain ⟨l,k⟩ := mem_inter.mp hj
  obtain ⟨x,m,rfl⟩ := mem_image.mp l
  obtain ⟨y,d,eq⟩ := mem_image.mp k
  obtain ⟨on,lo⟩ := mem_filter.mp m
  obtain ⟨on',off⟩ := mem_sdiff.mp d
  have hi : r+1 < dist S v y :=
    lt_of_not_ge fun low => off (mem_filter.mpr ⟨on',low⟩)
  have le := (span h on' (use y)).2
  rw [eq] at le
  exact mem_filter.mpr ⟨mem_univ _,(span h on (use x)).1.trans lo,by omega⟩

end OnlineReachabilityPreservers.Comparison.Separator.Ferry
