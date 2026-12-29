import VFTEmulators.Bets
namespace VFTEmulators.Thin
open Finset
noncomputable section
open scoped Classical
variable {A I : Type} [DecidableEq A] {k h z n : ℕ}

theorem groups (S : Finset A) (u : A → A)
    (cap : ∀ a, (S.filter fun x => u x = a).card ≤ z)
    (big : k*(h+z) ≤ S.card) :
    ∃ B : Fin h → Finset A, (∀ i, B i ⊆ S ∧ k ≤ ((B i).image u).card) ∧
      ∀ i j, i ≠ j → Disjoint (B i) (B j) := by
  induction h generalizing S with
  | zero => exact ⟨fun _ => ∅,fun i => i.elim0,fun i => i.elim0⟩
  | succ h ih =>
    have many : k ≤ (S.image u).card := by
      have a := card_le_mul_card_image_of_maps_to (s := S) (t := S.image u)
        (f := u) (fun x m => mem_image_of_mem _ m) z (fun x _ => cap x)
      by_contra! small
      nlinarith
    obtain ⟨T,sub,sz⟩ := exists_subset_card_eq many
    have ex : ∀ y : ↥T, ∃ x ∈ S, u x = y.val := fun y => mem_image.mp (sub y.property)
    choose v hv he using ex
    let U := univ.image v
    have us : U ⊆ S := by
      intro x hx; obtain ⟨y,_,rfl⟩ := mem_image.mp hx; exact hv y
    have uc : U.card ≤ k := card_image_le.trans (by simp [sz])
    have need : k*(h+z) ≤ (S \ U).card := by
      rw [card_sdiff_of_subset us]; apply Nat.le_sub_of_add_le; nlinarith
    obtain ⟨B,inc,dis⟩ := ih (S \ U) (fun a =>
      (card_le_card (filter_subset_filter _ sdiff_subset)).trans (cap a)) need
    refine ⟨Fin.cons U B,?_,?_⟩
    · intro i; cases i using Fin.cases with
      | zero =>
        rw [Fin.cons_zero]
        refine ⟨us,sz.ge.trans (card_le_card ?_)⟩
        intro y hy
        exact mem_image.mpr ⟨v ⟨y,hy⟩,mem_image_of_mem _ (mem_univ _),he _⟩
      | succ i =>
        rw [Fin.cons_succ]; exact ⟨(inc i).1.trans sdiff_subset,(inc i).2⟩
    have sep (i) : Disjoint (B i) U := disjoint_left.mpr fun _ m => (mem_sdiff.mp ((inc i).1 m)).2
    intro i j ne
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp_all only [Fin.cons_zero,
      Fin.cons_succ,Fin.succ_inj,ne_eq,not_true_eq_false] 
    · exact (sep _).symm
    exact dis _ _ ne

def len (m k L : ℕ) := 2*(m/k)*L

theorem sample [Fintype I] (S : Finset A) (B : I → Finset A)
    (sub : ∀ i, B i ⊆ S) (hk : 0 < k) {L : ℕ} (size : Fintype.card I < 2^L) :
    ∃ R ⊆ S, R.card ≤ len S.card k L ∧ ∀ i, k ≤ (B i).card → ∃ x ∈ B i, x ∈ R := by
  by_cases enough : k ≤ S.card
  · let b := 2*(S.card/k)
    have pos : 0 < S.card/k := Nat.div_pos enough hk
    have hb : 0 < b := by unfold b; omega
    let C (i : I) := (B i).subtype (· ∈ S)
    have cs (i) : (C i).card = (B i).card := by
      apply card_bij (fun x _ => x.val)
      · exact fun _ h => (mem_subtype.mp h)
      · exact fun _ _ _ _ h => Subtype.ext h
      exact fun x h => ⟨⟨x,sub i h⟩,mem_subtype.mpr h,rfl⟩
    have hd : Fintype.card ↥S ≤ b*k := by
      rw [Fintype.card_coe]
      exact (Nat.lt_mul_div_succ S.card hk).le.trans
        (by rw [mul_comm b]; exact Nat.mul_le_mul_left k (by unfold b;omega))
    let : Nonempty ↥S := (card_pos.mp (hk.trans_le enough)).to_subtype
    have ex : ∃ w, w ∉ bad b L C := by
      by_contra! all
      have h := bad_count C hb (r := L)
      rw [eq_univ_of_forall all,card_univ] at h
      exact (Nat.mul_lt_mul_of_pos_right size Fintype.card_pos).not_ge h
    obtain ⟨w,good⟩ := ex
    refine ⟨univ.image (fun i => (w i).val),?_,card_image_le.trans (by simp [len,b]),?_⟩
    · intro x h; obtain ⟨i,_,rfl⟩ := mem_image.mp h; exact (w i).property
    intro i big
    obtain ⟨j,hit⟩ := hits good i (hd.trans (Nat.mul_le_mul_left b ((cs i).symm ▸ big)))
    exact ⟨_,mem_subtype.mp hit,mem_image_of_mem (fun i => (w i).val) (mem_univ j)⟩
  refine ⟨∅,empty_subset _,by simp,fun i h => (enough (h.trans (card_le_card (sub i)))).elim⟩

end
end VFTEmulators.Thin
