import Better.Dense
namespace Better
open Finset
variable {V : Type*} {G H P Q : Arcs V} {S : Finset V} {E p : ℕ}

theorem Preserves.mono (h : Preserves G H P) {K : Arcs V} (le : H ⊆ K) :
    Preserves G K P := by
  intro d hd hr
  obtain ⟨n,sh,⟨w⟩⟩ := h _ hd hr
  exact ⟨n,sh,⟨w.mono le⟩⟩

theorem close (hs : Symm G) (le : H ⊆ G) :
    ∃ K ⊆ G, Symm K ∧ H ⊆ K ∧ K.card ≤ 2*H.card := by
  classical
  refine ⟨H ∪ H.image Prod.swap,?_,?_,subset_union_left,?_⟩
  · intro e he
    rcases mem_union.mp he with h|h
    · exact le h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact hs (le ha)
  · intro x y h
    rcases mem_union.mp h with h|h
    · exact mem_union_right _ (mem_image.mpr ⟨(x,y),h,rfl⟩)
    obtain ⟨⟨a,b⟩,ha,eq⟩ := mem_image.mp h
    simp only [Prod.swap_prod_mk,Prod.mk.injEq] at eq
    exact mem_union_left _ (by rw [← eq.1,← eq.2]; exact ha)
  · have v := card_union_le H (H.image Prod.swap)
    have u := card_image_le (s := H) (f := Prod.swap)
    omega

theorem repair_batch [Fintype V] (hs : Symm G)
    (sz : S.card = E) (hd : Diameter G S 2)
    (sq : Q.card = E^2) (splt : ∀ q ∈ Q, ∃ s ∈ S, Split G q s) :
    ∃ K ⊆ G, Symm K ∧ Preserves G K Q ∧
      ∃ t : ℕ, K.card ≤ 2*t ∧ t^2 ≤ Fintype.card V * (10*E^3 + t) := by
  classical
  let c := fun q : V × V => if h : q ∈ Q then Classical.choose (splt q h) else q.1
  have spec (q) (h : q ∈ Q) : c q ∈ S ∧ Split G q (c q) := by
    simp only [c,dite_eq_left h]
    exact Classical.choose_spec (splt q h)
  let A := Q.image (fun q => (c q,q.1))
  let B := Q.image (fun q => (c q,q.2))
  have source : Sources (A ∪ B) S := by
    intro d hd'
    rcases mem_union.mp hd' with h|h
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      exact (spec q hq).1
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      exact (spec q hq).1
  obtain ⟨H,le,hp,bound⟩ := cluster source hd
  obtain ⟨K,ks,sy,hk,count⟩ := close hs le
  refine ⟨K,ks,sy,?_,H.card,count,?_⟩
  · intro q hq _
    obtain ⟨a,b,sh,⟨u⟩,⟨v⟩⟩ := (spec q hq).2
    obtain ⟨i,hi,⟨l⟩⟩ := hp (c q,q.1) (mem_union_left _ (mem_image_of_mem _ hq)) ⟨a,⟨u.rev hs⟩⟩
    obtain ⟨j,hj,⟨r⟩⟩ := hp (c q,q.2) (mem_union_right _ (mem_image_of_mem _ hq)) ⟨b,⟨v⟩⟩
    have ij := Nat.add_le_add (hi (u.rev hs)) (hj v)
    exact ⟨i+j,fun _ w => ij.trans (sh w),⟨((l.mono hk).rev sy).join (r.mono hk)⟩⟩
  · have ha : A.card ≤ Q.card := card_image_le
    have hb : B.card ≤ Q.card := card_image_le
    have h := (card_union_le A B).trans (Nat.add_le_add ha hb)
    rw [sq] at h
    rw [sz] at bound
    apply bound.trans
    apply Nat.mul_le_mul_left
    apply Nat.add_le_add_right
    exact (Nat.mul_le_mul_right _ h).trans (by ring_nf; exact le_rfl)

theorem payment {n t : ℕ} (pa : p ≤ E^3) (pb : p^2 ≤ n*E^3)
    (h : t^2 ≤ n * (10*E^3 + t)) : p * t ≤ 5*n*E^3 := by
  by_cases small : t ≤ 2*n
  · have lt := Nat.mul_le_mul pa small
    nlinarith
  · have sq : t^2 ≤ 20*n*E^3 := by nlinarith
    have mul := Nat.mul_le_mul pb sq
    have cmp : (p*t)^2 ≤ (5*n*E^3)^2 := by
      rw [mul_pow]
      apply mul.trans
      calc
        _ = 20*(n*E^3)^2 := by ring
        _ ≤ 25*(n*E^3)^2 := Nat.mul_le_mul_right _ (by decide)
        _ = _ := by ring
    nlinarith

/-- Repeatedly remove a batch of E² original demands. Each repaired batch
is charged against the fixed original demand count p. -/
theorem iterate [Fintype V] (hs : Symm G) (pos : 0 < E) (pa : p ≤ E^3)
    (pb : p^2 ≤ Fintype.card V * E^3) (P : Arcs V) :
    ∃ K ⊆ G, Symm K ∧ Preserves G K P ∧
      p*K.card ≤ p*(8*Fintype.card V*E) + 10*Fintype.card V*E*P.card := by
  classical
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    obtain ⟨H,le,hp,R,⟨L⟩⟩ := labelled G P
    by_cases small : H.card ≤ 4*Fintype.card V*E
    · obtain ⟨K,ks,sy,hk,c⟩ := close hs le
      refine ⟨K,ks,sy,hp.mono hk,?_⟩
      have h : K.card ≤ 8*Fintype.card V*E := by nlinarith
      exact (Nat.mul_le_mul_left p h).trans (Nat.le_add_right _ _)
    obtain ⟨S,Q,sz,diam,sub,sq,hit⟩ := batch hs le L (Nat.lt_of_not_le small)
    obtain ⟨K,ks,sy,kp,t,ct,bt⟩ := repair_batch hs sz diam sq hit
    have non : Q.Nonempty := card_pos.mp (by rw [sq]; exact pow_pos pos _)
    obtain ⟨U,us,uy,up,bu⟩ := ih _ (sdiff_ssubset sub non)
    refine ⟨U ∪ K,union_subset us ks,?_,?_,?_⟩
    · intro x y h
      exact mem_union.mpr ((mem_union.mp h).imp (fun h => uy h) (fun h => sy h))
    · intro d hd hr
      by_cases h : d ∈ Q
      · exact kp.mono subset_union_right _ h hr
      exact up.mono subset_union_left _ (mem_sdiff.mpr ⟨hd,h⟩) hr
    · have pay := payment pa pb bt
      have bk : p*K.card ≤ 10*Fintype.card V*E*Q.card := by
        rw [sq]
        have m := Nat.mul_le_mul_left p ct
        nlinarith
      calc
        _ ≤ p*(U.card + K.card) := Nat.mul_le_mul_left _ (card_union_le U K)
        _ = p*U.card + p*K.card := Nat.mul_add _ _ _
        _ ≤ _ := (Nat.add_le_add bu bk).trans (by
          rw [Nat.add_assoc,← Nat.mul_add,card_sdiff_add_card_eq_card sub])
end Better
