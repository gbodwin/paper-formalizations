import OnlineReachabilityPreservers.InletPeel
import OnlineReachabilityPreservers.DetourLayer

/-! Independent cuts of row and vertex labels on the peeled part. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Inlet
open Finset MixedBlock
variable {n p L h : ℕ} {rows : Fin p → List (Fin n)}
  {S : Finset (Slot n p)} {A : Slot n p → Finset (Fin p)} {B : Slot n p → Finset (Fin n)}

theorem Cover.select (c : Cover rows L h S A B) (ph : 0 < h)
    (inside : S ⊆ cells (gridMixed rows L)) :
    ∃ T : Fin p → Finset (Fin n), cells T ⊆ S ∧ Safe rows L T ∧
      S.card ≤ (4*h)*(4*h)*∑ i, (T i).card := by
  let P (i : Fin p) := univ.filter fun x => (i,x) ∈ S
  have eq : cells P = S := by ext ⟨i,x⟩; simp [cell_mem,P]
  let sel (i : Fin p) := (P i).toList
  have nd (i) : (sel i).Nodup := nodup_toList _
  obtain ⟨mid,sub,first,ar⟩ := Detour.cut_incidence Prod.fst nd ph
    (fun v => (A v).erase v.1) (fun v => notMem_erase _ _)
    (fun v => (card_le_card (erase_subset ..)).trans (c.small v).1)
  obtain ⟨out,inc,last,ax⟩ := Detour.cut_incidence Prod.snd (fun i => (sub i).nodup (nd i)) ph
    (fun v => (B v).erase v.2) (fun v => notMem_erase _ _)
    (fun v => (card_le_card (erase_subset ..)).trans (c.small v).2)
  let T (i) := (out i).toFinset
  have mem {i x} : (i,x) ∈ cells T ↔ x ∈ out i := by simp [T,cell_mem]
  have below : cells T ⊆ S := by
    rintro ⟨i,x⟩ on
    rw [← eq,cell_mem]
    exact mem_toList.mp ((sub i).subset ((inc i).subset (mem.mp on)))
  refine ⟨T,below,?_,?_⟩
  · intro i a d x y z ia ic ac W wi wa wc ix iy bx az cz cy yx xz zy cross left right interval
    have whole : triangle i a d x y z ⊆ cells T := by
      simp only [triangle,insert_subset_iff,singleton_subset_iff,cell_mem]
      exact ⟨ix,iy,bx,az,cz,cy⟩
    have pat : Pattern rows L (triangle i a d x y z) :=
      ⟨whole.trans (below.trans inside),i,a,d,x,y,z,W,rfl,ia,ic,ac,wi,wa,wc,yx,xz,zy,
        cross,left,right,interval⟩
    obtain ⟨⟨j,u⟩,on,bad⟩ := c.hit _ pat (whole.trans below)
    apply bad
    rintro ⟨k,v⟩ active
    have hu := mem.mp (whole on)
    have hv := mem.mp (whole active)
    exact ⟨or_iff_not_imp_left.mpr fun ne hA =>
      ar j u ((inc j).subset hu) k v ((inc k).subset hv) (mem_erase.mpr ⟨ne,hA⟩),
      or_iff_not_imp_left.mpr fun ne hB => ax j u hu k v hv (mem_erase.mpr ⟨ne,hB⟩)⟩
  have count (i) : (T i).card = (out i).length :=
    List.toFinset_card_of_nodup ((inc i).nodup ((sub i).nodup (nd i)))
  rw [← eq,cell_count,mul_assoc]
  simp_rw [count]
  simpa only [sel,length_toList] using first.trans (Nat.mul_le_mul_left _ last)

end OnlineReachabilityPreservers.Inlet
