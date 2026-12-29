import Amplification.Upper
open SimpleGraph Finset Amplification
open scoped Classical
namespace Final
noncomputable section
variable {V : Type} {G : SimpleGraph V}
def near (G : SimpleGraph V) (x : V) (S : Finset V) :=
  ∀ y ∈ S, x = y ∨ G.Adj x y
def incident (A : Finset (Sym2 V)) (S : Finset V) :=
  A.filter fun e => ∃ x ∈ S, x ∈ e
def live (A : Finset (Sym2 V)) (U : Finset V) :=
  A.filter fun e => ∀ x ∈ e, x ∈ U

theorem mark (A : Finset (Sym2 V)) (sub : ∀ e ∈ A, e ∈ G.edgeSet)
    (r : ℕ) (hr : 0 < r)
    (stop : ∀ x S, near G x S → S.card = r → (incident A S).card < r^2)
    (U : Finset V) : (live A U).card ≤ U.card*r := by
  induction hd : U.card using Nat.strong_induction_on generalizing U with
  | h d ih =>
    by_cases he : U = ∅
    · have h : live A U = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e
        induction e using Sym2.inductionOn with
        | _ a b => intro hm; simpa [he] using (mem_filter.mp hm).2 a (by simp)
      simp [h]
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr he
    let B := U.filter fun y => x = y ∨ G.Adj x y
    have xb : x ∈ B := mem_filter.mpr ⟨hx,Or.inl rfl⟩
    have step : ∃ S ⊆ U, S.Nonempty ∧ (incident (live A U) S).card ≤ S.card*r := by
      by_cases big : r ≤ B.card
      · obtain ⟨T,ht,ct⟩ := exists_subset_card_eq (s := B.erase x)
          (show r-1 ≤ _ by rw [card_erase_of_mem xb]; omega)
        let S := insert x T
        have sb : S ⊆ B := insert_subset xb (ht.trans (erase_subset ..))
        have cs : S.card = r := by
          rw [show S = insert x T from rfl,card_insert_of_notMem
            (show x ∉ T from fun q => (notMem_erase _ _) (ht q)),ct]; omega
        refine ⟨S,sb.trans (filter_subset ..),insert_nonempty ..,?_⟩
        have h := stop x S (fun y hy => (mem_filter.mp (sb hy)).2) cs
        rw [cs,← sq]
        exact (card_le_card (fun e hm => mem_filter.mpr
          ⟨(mem_filter.mp (mem_filter.mp hm).1).1,(mem_filter.mp hm).2⟩)).trans h.le
      · refine ⟨{x},singleton_subset_iff.mpr hx,singleton_nonempty _,?_⟩
        rw [card_singleton,one_mul]
        have c : incident (live A U) {x} ⊆ B.image (fun y => s(x,y)) := by
          intro e
          induction e using Sym2.inductionOn with
          | _ a b =>
            intro hm
            obtain ⟨hm,y,hy,hmem⟩ := mem_filter.mp hm
            obtain ⟨ha,hb⟩ := mem_filter.mp hm
            have hg : G.Adj a b := sub _ ha
            have hxy := mem_singleton.mp hy
            subst y
            rcases Sym2.mem_iff.mp hmem with rfl|rfl
            · exact mem_image.mpr ⟨b,mem_filter.mpr ⟨hb b (by simp),Or.inr hg⟩,rfl⟩
            · exact mem_image.mpr ⟨a,mem_filter.mpr ⟨hb a (by simp),Or.inr hg.symm⟩,
                Sym2.eq_swap⟩
        exact (card_le_card c).trans (card_image_le.trans (by omega))
    obtain ⟨S,hs,hn,c⟩ := step
    have cs := card_sdiff_add_card_eq_card hs
    have hp := card_pos.mpr hn
    have h := ih _ (show (U \ S).card < d by omega) _ rfl
    have cover : live A U ⊆ live A (U \ S) ∪ incident (live A U) S := by
      intro e he
      by_cases h : ∃ x ∈ S, x ∈ e
      · exact mem_union_right _ (mem_filter.mpr ⟨he,h⟩)
      · obtain ⟨ha,hb⟩ := mem_filter.mp he
        exact mem_union_left _ (mem_filter.mpr ⟨ha,fun x hx => mem_sdiff.mpr
          ⟨hb x hx,fun hs => h ⟨x,hs,hx⟩⟩⟩)
    exact (card_le_card cover).trans ((card_union_le ..).trans ((Nat.add_le_add h c).trans
      (by rw [← add_mul,cs,hd])))
end
end Final
