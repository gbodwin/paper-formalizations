import BatchObstruction

namespace Better
open Finset
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- A constant-factor repair of the repeat step of Theorem 10. The selected
vertices occur on the actual input paths, for any fixed scheme. -/
theorem overlay_batch (π : Scheme G) (P : Finset (V × V)) (k : ℕ)
    (large : 4 * Fintype.card V * k < (overlay π P).ncard) :
    ∃ (S : Finset V) (Q : Arcs V), S.card = k ∧ Diameter (arcs G) S 2 ∧ Q ⊆ P ∧
      Q.card = k^2 ∧ ∀ p ∈ Q, ∃ i ≤ (π p).n, (π p).w.atV i ∈ S ∧
        Split (arcs G) p ((π p).w.atV i) := by
  classical
  let A := (arcs G).filter fun e => ∃ p i, p ∈ P ∧ i < (π p).n ∧
    (π p).w.atV i = e.1 ∧ (π p).w.atV (i+1) = e.2
  have cover : overlay π P ⊆ (fun e : V × V => s(e.1,e.2)) '' (A : Set (V × V)) := by
    rintro _ ⟨p,hp,i,hi,rfl⟩
    exact ⟨(_, _),mem_filter.mpr ⟨(π p).w.step i hi,p,i,hp,hi,rfl,rfl⟩,rfl⟩
  have m : (overlay π P).ncard ≤ A.card := by
    simpa using (Set.ncard_le_ncard cover).trans Set.ncard_image_le
  have hs : Symm (arcs G) := fun _ _ e => mem_arcs.mpr (mem_arcs.mp e).symm
  obtain ⟨S,sz,hd,big⟩ := dense_neighborhood hs (filter_subset _ _) (large.trans_le m)
  have spec (e : ↥A) : ∃ p i, p ∈ P ∧ i < (π p).n ∧
      (π p).w.atV i = e.val.1 ∧ (π p).w.atV (i+1) = e.val.2 :=
    (mem_filter.mp e.property).2
  choose pick idx ok using spec
  let U := A.attach.filter fun a => a.val.2 ∈ S
  let D := U.image pick
  have near (a b : ↥A) (ha : a ∈ U) (hb : b ∈ U) (eq : pick a = pick b) :
      idx b ≤ idx a + 2 := by
    obtain ⟨_,hi,_,e⟩ := ok a
    obtain ⟨_,hj,_,f⟩ := ok b
    rw [← eq] at hj f
    obtain ⟨m',hm,⟨w⟩⟩ := hd (show (π (pick a)).w.atV (idx a+1) ∈ S by
      rw [e];exact (mem_filter.mp ha).2) (show (π (pick a)).w.atV (idx b+1) ∈ S by
      rw [f];exact (mem_filter.mp hb).2)
    have := (π (pick a)).w.gap (Subset.refl _) (π (pick a)).sh hi hj w
    omega
  have h : U.card ≤ (D ×ˢ range 3).card := by
    apply card_le_card_of_injOn (fun a => (pick a, idx a % 3))
    · intro a ha
      exact mem_product.mpr ⟨mem_image_of_mem _ ha,mem_range.mpr (Nat.mod_lt _ (by decide))⟩
    intro a ha b hb eq
    have e : pick a = pick b := congrArg Prod.fst eq
    have r : idx a % 3 = idx b % 3 := congrArg Prod.snd eq
    have l := near a b ha hb e
    have u := near b a hb ha e.symm
    have i : idx a = idx b := by omega
    obtain ⟨_,_,x,y⟩ := ok a
    rw [e,i] at x y
    exact Subtype.ext (Prod.ext (x.symm.trans (ok b).2.2.1) (y.symm.trans (ok b).2.2.2))
  rw [card_product,card_range] at h
  have count := big.trans h
  obtain ⟨Q,sub,eq⟩ := exists_subset_card_eq (show k^2 ≤ D.card by omega)
  refine ⟨S,Q,sz,hd,?_,eq,?_⟩
  · intro p hp
    obtain ⟨a,_,rfl⟩ := mem_image.mp (sub hp)
    exact (ok a).1
  intro p hp
  obtain ⟨a,ha,rfl⟩ := mem_image.mp (sub hp)
  obtain ⟨_,hi,_,e⟩ := ok a
  let w := π (pick a)
  have le : idx a+1 ≤ w.n := hi
  exact ⟨idx a+1,hi,by rw [e]; exact (mem_filter.mp ha).2,
    idx a+1,w.n-(idx a+1),by rw [Nat.add_sub_of_le le]; exact w.sh,
    ⟨w.w.pre _ le⟩,⟨w.w.post _ le⟩⟩
end Better
