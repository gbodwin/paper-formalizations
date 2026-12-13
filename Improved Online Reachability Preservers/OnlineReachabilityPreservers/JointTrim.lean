import OnlineReachabilityPreservers.SpreadCleaning
import OnlineReachabilityPreservers.BalancedRegularization

/-! Reserve space for the small projection on the other side before
trimming. The two parts will fit in a single smaller rectangle. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Joint
open Finset
variable {E A B : Type*} [DecidableEq A] [DecidableEq B]
variable {u v a b : ℕ}

theorem trim (S : Finset E) (f : E → A) (ratio : a ≤ b)
    (fit : a*(S.image f).card ≤ b*u) :
    ∃ U ⊆ S, (U.image f).card ≤ u ∧ a*S.card ≤ b*U.card := by
  classical
  obtain ⟨T,_,size,keep⟩ := trim_weights_ratio (S.image f) (projectionFiberCard S f) ratio fit
  let U := S.filter fun x => f x ∈ T
  refine ⟨U,filter_subset _ _,?_,?_⟩
  · apply le_trans _ size
    apply card_le_card
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hx).2
  · have eq : S.card = ∑ y ∈ S.image f, projectionFiberCard S f y :=
      card_eq_sum_card_fiberwise (fun x hx => mem_image_of_mem f hx)
    rw [eq]
    unfold projectionFiberCard at *
    rw [sum_card_fiberwise_eq_card_filter (s:=S) (t:=T) (g:=f)] at keep
    exact keep

theorem pack [DecidableEq E] (R V : Finset E) (f : E → A) (g : E → B)
    (ratio : a ≤ b) (pb : 0 < b)
    (rows : a*(V.image f).card + b*(R.image f).card ≤ b*u)
    (cols : a*(R.image g).card + b*(V.image g).card ≤ b*v) :
    ∃ U ⊆ R ∪ V, (U.image f).card ≤ u ∧ (U.image g).card ≤ v ∧
      a*(R ∪ V).card ≤ b*U.card := by
  classical
  have smallR : (R.image f).card ≤ u := Nat.le_of_mul_le_mul_left (by omega : b*(R.image f).card ≤ b*u) pb
  have smallV : (V.image g).card ≤ v := Nat.le_of_mul_le_mul_left (by omega : b*(V.image g).card ≤ b*v) pb
  have room : a*((V \ R).image f).card ≤ b*(u-(R.image f).card) := by
    rw [Nat.mul_sub]
    apply (Nat.mul_le_mul_left _ (card_le_card (image_mono f (sdiff_subset (s:=V) (t:=R))))).trans
    omega
  obtain ⟨X,xsub,xsize,xmass⟩ := trim R g ratio (u:=v-(V.image g).card) (by rw [Nat.mul_sub];omega)
  obtain ⟨Y,ysub,ysize,ymass⟩ := trim (V \ R) f ratio room
  have ys : Y ⊆ V := ysub.trans sdiff_subset
  have dis : Disjoint X Y := disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (ysub hy)).2 (xsub hx)
  refine ⟨X ∪ Y,union_subset_union xsub ys,?_,?_,?_⟩
  · rw [image_union]
    apply (card_union_le _ _).trans
    have := card_le_card (image_mono f xsub)
    omega
  · rw [image_union]
    apply (card_union_le _ _).trans
    have := card_le_card (image_mono g ys)
    omega
  · have eq : R ∪ V = R ∪ (V \ R) := by ext; simp
    rw [eq,card_union_of_disjoint dis,mul_add]
    apply (Nat.mul_le_mul_left _ (card_union_le _ _)).trans
    rw [mul_add]
    exact Nat.add_le_add xmass ymass

end OnlineReachabilityPreservers.Joint
