import Unlayered.InnerCounts
import Unlayered.Routes
namespace Unlayered.ConstructionAudit
open Grid Product Finset Inner Annulus
open scoped Classical
noncomputable section

theorem long_direction : Conditions 8 16 2 {(2,2)} ∧ (2:ℤ)^2+2^2 > 2^2 := by
  refine ⟨⟨by decide,?_,Base.strong_of_exposed ?_⟩,by decide⟩
  · simp
  · intro v hv
    simp only [Set.mem_singleton_iff] at hv
    subst v
    exact ⟨1,0,by norm_num [Base.Exposes]⟩

theorem outer_width (k : ℕ) (h : 0 < k) :
    16*(4*k)^2 ≤ 12*k*(24*k) ∧ 12*k < 4*(4*k) := by constructor <;> nlinarith

variable (C : Config)

theorem shared_point {a b : C.Demand} {i j : ℕ}
    (hi : i ≤ len C.ho a) (hj : j ≤ len C.ho b) (e : C.loc a i = C.loc b j)
    (d : a.2 = b.2) : a = b ∧ i = j := C.vertex_unique hi hj e d

def visits (o : C.O) := univ.filter fun a : C.Demand => ∃ i ≤ len C.ho a, C.loc a i = o

theorem copy_load (o : C.O) : (visits C o).card ≤ C.outer.card := by
  let f := fun a : C.Demand => a.2
  have hle := card_le_univ ((visits C o).image f)
  rw [Fintype.card_coe] at hle
  refine le_trans (le_of_eq (card_image_of_injOn (f := f) ?_).symm) hle
  intro a ha b hb d
  obtain ⟨i,hi,h⟩ := (mem_filter.mp ha).2
  obtain ⟨j,hj,k⟩ := (mem_filter.mp hb).2
  exact (shared_point C hi hj (h.trans k.symm) d).1

theorem incident_bound (o : C.O) :
    ((visits C o) ×ˢ (univ : Finset Bool)).card ≤ 2*C.outer.card := by
  rw [card_product,card_univ,Fintype.card_bool,mul_comm];exact Nat.mul_le_mul_left _ (copy_load C o)

theorem empty_corner (o : C.O) (hx : x o = 1) (hy : y o = C.oh) : visits C o = ∅ := by
  apply eq_empty_of_forall_notMem
  intro a ha
  obtain ⟨i,hi,h⟩ := (mem_filter.mp ha).2
  obtain ⟨u,v⟩ := coords C.ho a hi
  unfold Config.loc at h
  rw [h,hx] at u
  rw [h,hy] at v
  have hs := a.1.property
  have hx' : 1 ≤ x a.1.val := by unfold x;omega
  have hp : 0 < a.2.val.1 := by have := (C.ho.shape _ a.2.property).1;unfold Start at hs;omega
  have hi0 : i = 0 := by
    by_contra hn
    have := mul_pos (by omega : (0:ℤ) < i) hp
    omega
  subst i
  simp only [Nat.cast_zero,zero_mul,add_zero] at v
  have := hs.2
  unfold y at *
  omega

theorem mean_load (hr : 2 ≤ C.ro) (hh : 2 ≤ C.oh) :
    let visitsTotal := ∑ a : C.Demand, len C.ho a
    C.ow*C.oh*C.outer.card ≤ 18*visitsTotal ∧ 2*visitsTotal ≤ C.ow*C.oh*C.outer.card := by
  have h := edge_bounds C.ho hr hh
  rw [edge_count C.ho] at h
  exact h

theorem stationary_component {c r dx dy : ℤ} (h : Step r c dx dy) : |dy| ≤ c^2 := by
  obtain ⟨i,hi,he⟩ := h
  obtain ⟨ha,hb⟩ := Y_bounds hi
  rw [abs_le];rcases he with ⟨_,rfl⟩|⟨_,rfl⟩ <;> constructor <;> linarith

theorem largest_angle {c : ℕ} (hc : 2 ≤ c) (v : Vec) (hv : v ∈ InnerGrid.W c) :
    angle v ≤ angle (X ((c:ℤ)^102) c 1,Y c 1) := by
  change v ∈ (InnerGrid.W c : Set Vec) at hv
  rw [InnerGrid.exact_set] at hv
  obtain ⟨i,hi,rfl⟩ := hv
  have hc' : 2 ≤ (c:ℤ) := by omega
  have hr := radius hc'
  have h := hi.1
  have hp : 0 < X ((c:ℤ)^102) c 1 := by unfold X;linarith [sq_nonneg (c:ℤ)]
  have hq : X ((c:ℤ)^102) c 1 ≤ X ((c:ℤ)^102) c i := by unfold X;omega
  have hy : Y c i ≤ Y c 1 := by nlinarith [twiceY c i,twiceY c 1]
  rw [angle,angle,Real.arctan_le_arctan_iff]
  unfold Annulus.slope
  dsimp only
  rw [div_le_div_iff₀ (by exact_mod_cast hp.trans_le hq) (by exact_mod_cast hp)]
  exact_mod_cast mul_le_mul hy hq hp.le (Y_bounds (show Valid (c:ℤ) 1 from ⟨le_rfl,by omega⟩)).1

theorem half_route {ι α : Type*} [Fintype ι] [DecidableEq α] (F : ι → Finset α)
    (H : Finset α) (hd : ((univ : Finset ι) : Set ι).PairwiseDisjoint F)
    (hs : 2*H.card < (univ.biUnion F).card) :
    ∃ i, 2*(F i ∩ H).card < (F i).card := by
  by_contra! hn
  have hd' : ((univ : Finset ι) : Set ι).PairwiseDisjoint (fun i => F i ∩ H) :=
    fun _ ha _ hb he => Disjoint.mono inter_subset_left inter_subset_left (hd ha hb he)
  have h := card_le_card (show univ.biUnion (fun i => F i ∩ H) ⊆ H from biUnion_subset.mpr (fun _ _ => inter_subset_right))
  rw [card_biUnion hd'] at h
  rw [card_biUnion hd] at hs
  have hh := sum_le_sum (s := univ) fun i _ => hn i
  rw [← mul_sum] at hh
  omega
end
end Unlayered.ConstructionAudit
