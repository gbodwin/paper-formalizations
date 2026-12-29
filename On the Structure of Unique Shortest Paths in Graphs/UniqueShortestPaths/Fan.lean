import UniqueShortestPaths.Polar

/-! A disk characteristic map from a cyclic list of triangular sectors.
The boundary may have arbitrary further identifications. -/
noncomputable section
namespace UniqueShortestPaths.Surface
open Topology Function Set Metric
open scoped Classical unitInterval
variable {F : Type*}

open Polar
variable {n : ℕ} [NeZero n] {Z : Type*} [TopologicalSpace Z]

structure Fan (n : ℕ) [NeZero n] (Z : Type*) [TopologicalSpace Z] where
  sector : Fin n → I → I → Z
  cont : ∀ k, Continuous (fun p : I × I => sector k p.1 p.2)
  seam : ∀ k r, sector k r 1 = sector (advance k) r 0
  center : ∀ k l u v, sector k 0 u = sector l 0 v

def includeDisk (z : OpenDisk) : Disk := ⟨z.val,ball_subset_closedBall z.property⟩
theorem inside (z : OpenDisk) : ‖(includeDisk z).val‖ < 1 := by
  simpa only [includeDisk,mem_ball,dist_zero_right] using z.property

namespace Fan
variable (f : Fan n Z)
def pieces : C(Fin n × I × I, Z) :=
  ⟨fun p => f.sector p.1 p.2.1 p.2.2,continuous_prod_of_discrete_left.mpr f.cont⟩

theorem normalize (k : Fin n) (r u : I) :
    ∃ (l : Fin n) (v : I), v.val < 1 ∧ loc k r u = loc l r v ∧
      f.sector k r u = f.sector l r v := by
  rcases u.property.2.eq_or_lt with h|h
  · obtain rfl : u = 1 := Subtype.ext h
    exact ⟨advance k,0,zero_lt_one,loc_next _ _,f.seam _ _⟩
  exact ⟨k,u,h,rfl,rfl⟩

theorem factors : FactorsThrough f.pieces (disk n) := by
  rintro ⟨k,r,u⟩ ⟨l,t,v⟩ (h : loc k r u = loc l t v)
  obtain ⟨i,a,ha,hi,hs⟩ := f.normalize k r u
  obtain ⟨j,b,hb,hj,ht⟩ := f.normalize l t v
  refine hs.trans (Eq.trans ?_ ht.symm)
  rw [hi,hj] at h
  obtain ⟨rfl,hz|⟨rfl,rfl⟩⟩ := equal ha hb h
  · obtain rfl : r = 0 := Subtype.ext hz
    exact f.center _ _ _ _
  rfl

def fill : C(Disk,Z) := (Polar.quotient n).lift f.pieces f.factors
theorem fill_sector (k : Fin n) (r u : I) : f.fill (loc k r u) = f.sector k r u :=
  ContinuousMap.congr_fun ((Polar.quotient n).lift_comp f.pieces f.factors) (k,r,u)

def interior (z : OpenDisk) := f.fill (includeDisk z)

theorem point_of (k : Fin n) (r u : I) (hr : r.val < 1) :
    f.sector k r u ∈ range f.interior := by
  have hi : (loc k r u).val ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball,dist_zero_right,radius]; exact hr
  exact ⟨⟨_,hi⟩,f.fill_sector _ _ _⟩

theorem represent (z : OpenDisk) :
    ∃ (k : Fin n) (r u : I), r.val < 1 ∧ u.val < 1 ∧ loc k r u = includeDisk z ∧
      f.interior z = f.sector k r u := by
  obtain ⟨k,r,u,hu,h⟩ := full (n := n) (includeDisk z)
  exact ⟨k,r,u,by rw [← radius k r u,h]; exact inside z,hu,h,by
    rw [interior,← h,fill_sector]⟩

theorem embedding [T2Space Z] (ho : IsOpen (range f.interior))
    (hi : ∀ x : OpenDisk, ∀ y : Disk, f.interior x = f.fill y → includeDisk x = y) :
    IsOpenEmbedding f.interior := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (f.fill.continuous.comp (continuous_subtype_val.subtype_mk _))
    (fun x y h => Subtype.ext (congrArg (fun z : Disk => z.val) (hi x (includeDisk y) h))) ?_
  intro A hA
  have hop : IsOpen (includeDisk '' A) := by
    have hh := isOpen_ball.isOpenMap_subtype_val A hA
    rw [show includeDisk '' A = Subtype.val ⁻¹' (Subtype.val '' A) by
      ext z
      exact ⟨by rintro ⟨x,hx,rfl⟩; exact ⟨x,hx,rfl⟩,
        by rintro ⟨x,hx,h⟩; exact ⟨x,hx,Subtype.ext h⟩⟩]
    exact hh.preimage continuous_subtype_val
  have he : f.interior '' A = range f.interior \ (f.fill '' (includeDisk '' A)ᶜ) := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨⟨x,rfl⟩,?_⟩
      rintro ⟨y,hy,hey⟩
      exact hy ⟨x,hx,hi x y hey.symm⟩
    rintro ⟨⟨x,rfl⟩,hn⟩
    have h : includeDisk x ∈ includeDisk '' A := Classical.byContradiction
      fun h => hn ⟨includeDisk x,h,rfl⟩
    obtain ⟨y,hy,he⟩ := h
    exact ⟨y,hy,congrArg f.fill he⟩
  rw [he]
  exact ho.sdiff (f.fill.continuous.isClosedMap _ hop.isClosed_compl)

end Fan
end UniqueShortestPaths.Surface
