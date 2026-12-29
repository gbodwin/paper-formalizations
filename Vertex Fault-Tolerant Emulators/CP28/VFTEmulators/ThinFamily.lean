import VFTEmulators.Thin
namespace VFTEmulators.Thin
open Finset
noncomputable section
open scoped Classical
variable {A I : Type} [DecidableEq A] [Fintype I] {k h z L : ℕ}

theorem family (S : Finset A) (B : I → Finset A) (u : I → A → A)
    (sub : ∀ i, (B i).image (u i) ⊆ S)
    (cap : ∀ i a, ((B i).filter fun x => u i x = a).card ≤ z)
    (hk : 0 < k) (size : Fintype.card I * h < 2^L) :
    ∃ R ⊆ S, R.card ≤ len S.card k L ∧
      ∀ i, k*(h+z) ≤ (B i).card → h ≤ ((B i).filter fun x => u i x ∈ R).card := by
  let goal (i : I) := k*(h+z) ≤ (B i).card
  have ex (i) : ∃ C : Fin h → Finset A, (∀ j, C j ⊆ B i) ∧
      (goal i → (∀ j, k ≤ ((C j).image (u i)).card) ∧
        ∀ j l, j ≠ l → Disjoint (C j) (C l)) := by
    by_cases g : goal i
    · obtain ⟨C,m,d⟩ := groups _ _ (cap i) g
      exact ⟨C,fun j => (m j).1,fun _ => ⟨fun j => (m j).2,d⟩⟩
    exact ⟨fun _ => ∅,fun _ => empty_subset _,fun e => (g e).elim⟩
  choose C subC ok using ex
  let T := fun i : I × Fin h => (C i.1 i.2).image (u i.1)
  obtain ⟨R,rs,rc,hits⟩ := sample S T (fun i => (image_mono _ (subC i.1 i.2)).trans
    (sub i.1)) hk (L := L) (by simpa using size)
  refine ⟨R,rs,rc,fun i gi => ?_⟩
  obtain ⟨lo,dis⟩ := ok i gi
  have pick (j : Fin h) : ∃ x ∈ C i j, u i x ∈ R := by
    obtain ⟨a,ha,hit⟩ := hits (i,j) (lo j)
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact ⟨x,hx,hit⟩
  choose v m hit using pick
  have inj : Function.Injective v := by
    intro j l eq
    by_contra ne
    exact disjoint_left.mp (dis j l ne) (m j) (eq.symm ▸ m l)
  have inc : univ.image v ⊆ (B i).filter fun x => u i x ∈ R := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨subC _ _ (m j),hit j⟩
  simpa [card_image_of_injective _ inj] using card_le_card inc

end
end VFTEmulators.Thin
