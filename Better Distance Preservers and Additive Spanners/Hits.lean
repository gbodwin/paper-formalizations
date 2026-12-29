import Neighbors
namespace Better.Greedy
open Finset
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

noncomputable def used (π : Table G) (P : Arcs V) : Arcs V := by
  classical
  exact (arcs G).filter fun e => ∃ p i, p ∈ P ∧ i < (π p).n ∧
    (π p).atV i = e.1 ∧ (π p).atV (i+1) = e.2

theorem used_rest (π : Table G) (P : Arcs V) {x y : V} (h : (x,y) ∈ used π P) :
    (rest π P).Adj x y := by
  classical
  unfold used at h
  obtain ⟨p,i,hp,hi,e,f⟩ := (mem_filter.mp h).2
  exact ⟨p,hp,i,hi,by rw [e,f]⟩

theorem hits [DecidableEq V] (π : Table G) (P : Arcs V) (k : ℕ)
    (large : 4 * Fintype.card V * k < (rest π P).edgeSet.ncard) :
    ∃ (S : Finset V) (Q : Arcs V), S.card = k ∧ Diameter (arcs G) S 2 ∧
      Heavy (used π P) S k ∧ Q ⊆ P ∧ Q.card = k^2 ∧
      ∀ p ∈ Q, ∃ i ≤ (π p).n, (π p).atV i ∈ S ∧ 0 < (π p).n := by
  classical
  let A := used π P
  have cover : (rest π P).edgeSet ⊆ (fun e : V × V => s(e.1,e.2)) '' (A : Set (V × V)) := by
    rw [rest_eq]
    rintro _ ⟨p,hp,i,hi,rfl⟩
    exact ⟨(_, _),mem_filter.mpr ⟨(π p).step i hi,p,i,hp,hi,rfl,rfl⟩,rfl⟩
  have m : (rest π P).edgeSet.ncard ≤ A.card := by
    simpa using (Set.ncard_le_ncard cover).trans Set.ncard_image_le
  have hs : Symm (arcs G) := fun _ _ e => mem_arcs.mpr (mem_arcs.mp e).symm
  obtain ⟨S,sz,hd,nb,big⟩ := high (H := A) hs (filter_subset _ _) (large.trans_le m)
  have spec (e : ↥A) : ∃ p i, p ∈ P ∧ i < (π p).n ∧
      (π p).atV i = e.val.1 ∧ (π p).atV (i+1) = e.val.2 :=
    (mem_filter.mp e.property).2
  choose pick idx ok using spec
  let U := A.attach.filter fun a => a.val.2 ∈ S
  let D := U.image pick
  have near (a b : ↥A) (ha : a ∈ U) (hb : b ∈ U) (eq : pick a = pick b) :
      idx b ≤ idx a + 2 := by
    obtain ⟨_,hi,_,e⟩ := ok a
    obtain ⟨_,hj,_,f⟩ := ok b
    rw [← eq] at hj f
    obtain ⟨m',hm,⟨w⟩⟩ := hd (show (π (pick a)).atV (idx a+1) ∈ S by
      rw [e];exact (mem_filter.mp ha).2) (show (π (pick a)).atV (idx b+1) ∈ S by
      rw [f];exact (mem_filter.mp hb).2)
    let r := (π (pick a)).route (Or.inl (by omega))
    have := r.w.gap (Subset.refl _) (π (pick a)).sh hi hj w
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
  refine ⟨S,Q,sz,hd,nb,?_,eq,?_⟩
  · intro p hp
    obtain ⟨a,_,rfl⟩ := mem_image.mp (sub hp)
    exact (ok a).1
  intro p hp
  obtain ⟨a,ha,rfl⟩ := mem_image.mp (sub hp)
  obtain ⟨_,hi,_,e⟩ := ok a
  exact ⟨idx a+1,hi,by rw [e]; exact (mem_filter.mp ha).2,by omega⟩
end Better.Greedy
