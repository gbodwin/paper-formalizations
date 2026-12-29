import EpicFail.AllMeets
noncomputable section
namespace EpicFail.Odd
variable {V : Type*} [DecidableEq V] {H : Edges V} {B : Blocks V}
  {r : Sym2 V → ℕ} {m : ℕ} {u v w z s t : V}

theorem as_three (h : SCUM H r B 1 u v [s] [t]) : Three.ThreePath H r B s t u v := by
  have left := h.earlier s(u,s) (by simp [edges])
  have right := h.earlier s(v,t) (by simp [edges])
  have out := h.outward
  rw [chain,chain,Sym2.eq_swap (a := v) (b := u)] at out
  refine ⟨h.simple,h.middle,left.1,right.1,left.2,right.2,?_,?_⟩
  · intro a ha hs
    exact out.1.1 _ (by simp) (Finset.mem_biUnion.mpr
      ⟨a,Finset.mem_union_left _ ha,Sym2.mem_toFinset.mpr hs⟩)
  · intro a ha ht
    exact out.2.1 _ (by simp) (Finset.mem_biUnion.mpr
      ⟨a,Finset.mem_union_left _ ha,Sym2.mem_toFinset.mpr ht⟩)

/-- Lemmas 5.1 and 5.2, including the equal-rank case. -/
theorem three_meet (hc : Three.Clean H r B m)
    (p : SCUM H r B 1 u v [s] [t]) (q : SCUM H r B 1 w z [s] [t])
    (ne : spine u v [s] [t] ≠ spine w z [s] [t]) (le : r s(w,z) ≤ r s(u,v)) :
    u ≠ w ∧ v ≠ z ∧ u ≠ z ∧ v ≠ w ∧ s(w,z) ∈ Three.row B s(u,v) := by
  refine Three.meet hc (as_three p) (as_three q) (lt_of_le_of_ne le ?_)
  intro eq
  rcases Sym2.eq_iff.mp (hc.inj q.middle p.middle eq) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ne rfl
  · exact Three.no_cross hc (as_three p) (as_three q) le

variable [Fintype V]

def overlapping (H : Edges V) (u v w z : V) :=
  if u ≠ w ∧ v ≠ z then
    (Three.common H u w ×ˢ Three.common H v z).image
      fun a => ([a.1,u,v,a.2],[a.1,w,z,a.2])
  else ∅

theorem lemma_four_five (hc : Three.Clean H r B m) :
    ∃ S : Finset (List V × List V), S.card ≤ 2*(H.card*(2*(m*(2*(m+1)^2)))) ∧
      ∀ P Q, IsMeet H r B 1 P Q → (P,Q) ∈ S := by
  let U := fun u v => both (Three.row B s(u,v)) (overlapping H u v)
  refine ⟨symmClosure (both H U),(closure_bound _).trans (Nat.mul_le_mul_left _ ?_),
    close_meets _ ?_⟩
  · apply two_bound
    intro u v he
    refine (two_bound _ _ ?_).trans (Nat.mul_le_mul_right _ (hc.sparse _ he))
    intro w z _
    unfold overlapping
    split
    · rename_i h
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product,sq]
      exact Nat.mul_le_mul (Three.common_bound hc h.1) (Three.common_bound hc h.2)
    · simp
  intro u v w z p q c d hp hq eq eq2 ne le
  obtain ⟨s,rfl⟩ := List.length_eq_one_iff.mp hp.left
  obtain ⟨t,rfl⟩ := List.length_eq_one_iff.mp hp.right
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp hq.left
  obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp hq.right
  change s = a at eq
  change t = b at eq2
  subst a b
  obtain ⟨h1,h2,_,_,hb⟩ := three_meet hc hp hq ne le
  refine two_mem hp.middle (two_mem hb ?_)
  rw [overlapping,ite_eq_left (And.intro h1 h2)]
  exact Finset.mem_image.mpr ⟨(s,t),Finset.mem_product.mpr ⟨Three.mem_common.mpr
    ⟨(as_three hp).fst,(as_three hq).fst⟩,Three.mem_common.mpr
    ⟨(as_three hp).snd,(as_three hq).snd⟩⟩,rfl⟩

end EpicFail.Odd
