import SubsetFT.ProjectionOrder
namespace SubsetFT.Costs
open Directed Sharp Rect Scale Std Path Path.Plan
variable {n L K k q N : Nat}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A]
variable {F : Plan n A} {W X S : Hit.V n} {P : Fin n → Fin n → Prop}

open Select
variable {y z t : Fin n}

theorem lowest (yt : F.anc y t) (yz : F.anc y z) :
    ∃ w, LCA F.anc w t z := by
  let M := fun w d => F.anc w t ∧ F.anc w z ∧ d = (F.area w).length
  obtain ⟨w,_,_,⟨wt,wz,rfl⟩,lo⟩ := minimum (A := Nat) (List.finRange n) M
    (fun _ _ d g => ⟨d,g,fun _ q => Nat.le_of_eq (g.2.2.trans q.2.2.symm)⟩)
    ⟨y,List.mem_finRange _,_,yt,yz,rfl⟩
  refine ⟨w,wt,wz,?_⟩
  intro v vt vz
  rcases vt.compare wt with a|b
  · exact a
  apply Classical.byContradiction
  intro bad
  have no : w ∉ F.area v := fun m => bad (member_branch.mp m)
  have len := (List.nodup_cons.mpr ⟨no,branch_nd⟩).length_le_of_subset
    (l₂ := F.area w) (by
      intro u m
      rcases List.mem_cons.mp m with rfl|m
      · exact member_branch.mpr wt.self
      exact member_branch.mpr (b.trans (member_branch.mp m)))
  rw [List.length_cons] at len
  exact Nat.not_lt_of_ge (lo v (List.mem_finRange _) _ ⟨vt,vz,rfl⟩) len

/-- For a full chain and a sorted target list, the band test is precisely
a cut at the LCA of z and the next group. Groups are counted from the end. -/
theorem boundary (sorted : Ordered F X S) (yz : F.anc y z)
    (full : ∀ v, v ∈ X ↔ F.anc y v ∧ F.anc v z)
    (localS : ∀ t, t ∈ S → F.anc y t) (pk : 0 < K)
    (positive : 0 < q*K) (fit : q*K ≤ S.length) :
    let i := S.length - q*K
    ∃ w, w ∈ X ∧
      (∀ t, t ∈ (S.drop i).take K → F.anc w t) ∧
      (∀ v, F.anc v z → (∀ t, t ∈ (S.drop i).take K → F.anc v t) → F.anc v w) ∧
      ∀ x, x ∈ X → (q ≤ band F.anc S K x ↔ F.anc x w) := by
  intro i
  have hi : i < S.length := by unfold i;omega
  obtain ⟨w,wt,wz,meet⟩ := lowest (localS _ (List.getElem_mem hi)) yz
  have hw := (full w).mpr ⟨meet _ (localS _ (List.getElem_mem hi)) yz,wz⟩
  refine ⟨w,hw,?_,?_,?_⟩
  · intro t ht
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp ht
    rw [List.getElem_take,List.getElem_drop]
    cases j with
    | zero => exact wt
    | succ j =>
      exact List.pairwise_iff_getElem.mp (sorted w hw) i (i+j.succ) hi
        (by rw [List.length_take,List.length_drop] at hj;omega) (by omega) wt
  · intro v vz all
    apply meet v _ vz
    apply all
    have h0 : 0 < ((S.drop i).take K).length := by
      rw [List.length_take,List.length_drop];omega
    exact List.mem_iff_getElem.mpr ⟨0,h0,by rw [List.getElem_take,List.getElem_drop];rfl⟩
  intro x hx
  have eq : S.length-i = q*K := by unfold i;omega
  rw [band,Nat.le_div_iff_mul_le pk,← eq,← suffixCount (sorted x hx) hi]
  exact ⟨fun xt => meet x xt ((full x).mp hx).2,fun xw => xw.trans wt⟩
end SubsetFT.Costs
