import Amplification.Partition
open Finset
namespace Amplification
open scoped Classical
noncomputable section

variable {X L R : Type} [Fintype X] (f : X → L) (g : X → R)

def Bounded (a : ℕ) := ∀ y, (univ.filter fun x => f x = y).card ≤ a

/-- Greedy packing into disjoint matchings. The last row loses at most
two slots of candidates for each previously selected cell in that row. -/
theorem packing {a j r : ℕ} (hf : Bounded f a) (hg : Bounded g a)
    (room : j*r + 2*((r-1)*a) ≤ Fintype.card X) (hx : 0 < Fintype.card X) :
    ∃ m : Fin j × Fin r ↪ X,
      (∀ i, Function.Injective (fun u => f (m (i,u)))) ∧
      (∀ i, Function.Injective (fun u => g (m (i,u)))) := by
  let U := Fin j × Fin r
  have aux (s : Finset U) : ∃ m : U → X, Set.InjOn m s ∧
      ∀ p ∈ s, ∀ q ∈ s, p.1 = q.1 → p ≠ q →
        f (m p) ≠ f (m q) ∧ g (m p) ≠ g (m q) := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨x⟩ := Fintype.card_pos_iff.mp hx
      exact ⟨fun _ => x, by simp⟩
    | @insert p s hn ih =>
      obtain ⟨m,hin,hsep⟩ := ih
      let row := s.filter fun q => p.1 = q.1
      have small : row.card ≤ r-1 := by
        have sub : row ⊆ (univ.erase p.2).image (fun q : Fin r => (p.1,q)) := by
          rintro ⟨i,u⟩ h
          obtain ⟨h,he⟩ := mem_filter.mp h
          change p.1 = i at he
          subst i
          have hu : u ≠ p.2 := by intro e; subst u; exact hn h
          exact mem_image.mpr ⟨u,mem_erase.mpr ⟨hu,mem_univ _⟩,rfl⟩
        exact ((card_le_card sub).trans card_image_le).trans (by simp)
      have fewer : s.card < j*r := by
        have h := card_le_univ (insert p s)
        rw [card_insert_of_notMem hn] at h
        simpa [U] using h
      let bad (q : U) := (univ.filter fun x => f x = f (m q)) ∪
        (univ.filter fun x => g x = g (m q))
      have hb (q : U) (_ : q ∈ row) : (bad q).card ≤ a+a :=
        (card_union_le ..).trans (Nat.add_le_add (hf _) (hg _))
      let B := s.image m ∪ row.biUnion bad
      have hB : B.card < Fintype.card X := by
        have h := (card_union_le (s.image m) (row.biUnion bad)).trans
          (Nat.add_le_add card_image_le ((card_biUnion_le_card_mul row bad _ hb).trans
            (Nat.mul_le_mul_right _ small)))
        rw [mul_add] at h
        unfold B; omega
      obtain ⟨x,hx⟩ : ∃ x, x ∉ B := by
        by_contra! h
        have hs : univ ⊆ B := fun y _ => h y
        exact hB.not_ge (by simpa using card_le_card hs)
      have fresh (q : U) (hq : q ∈ s) : x ≠ m q := fun e =>
        hx (mem_union_left _ (mem_image.mpr ⟨q,hq,e.symm⟩))
      have sep (q : U) (hq : q ∈ s) (he : p.1 = q.1) :
          f x ≠ f (m q) ∧ g x ≠ g (m q) := by
        have hh : x ∉ bad q := fun h =>
          hx (mem_union_right _ (mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨hq,he⟩,h⟩))
        simpa [bad] using hh
      let m' := Function.update m p x
      have eq (q) (hq : q ∈ s) : m' q = m q :=
        Function.update_of_ne (fun e : q = p => hn (e ▸ hq)) _ _
      have atp : m' p = x := Function.update_self ..
      refine ⟨m',?_,?_⟩
      · intro q hq0 z hz0 e
        rcases mem_insert.mp hq0 with rfl|hq <;> rcases mem_insert.mp hz0 with rfl|hz
        · rfl
        · rw [atp,eq _ hz] at e; exact (fresh _ hz e).elim
        · rw [atp,eq _ hq] at e; exact (fresh _ hq e.symm).elim
        · rw [eq _ hq,eq _ hz] at e; exact hin hq hz e
      · intro q hq0 z hz0 he ne
        rcases mem_insert.mp hq0 with rfl|hq <;> rcases mem_insert.mp hz0 with rfl|hz
        · contradiction
        · rw [atp,eq _ hz]; exact sep _ hz he
        · rw [atp,eq _ hq]
          exact ⟨(sep _ hq he.symm).1.symm,(sep _ hq he.symm).2.symm⟩
        · rw [eq _ hq,eq _ hz]; exact hsep _ hq _ hz he ne
  obtain ⟨m,hin,hs⟩ := aux univ
  refine ⟨⟨m, fun _ _ e => hin (mem_univ _) (mem_univ _) e⟩,?_,?_⟩
  · intro i u v he
    by_contra h
    exact (hs (i,u) (mem_univ _) (i,v) (mem_univ _) rfl (fun e => h (congrArg Prod.snd e))).1 he
  · intro i u v he
    by_contra h
    exact (hs (i,u) (mem_univ _) (i,v) (mem_univ _) rfl (fun e => h (congrArg Prod.snd e))).2 he

end
end Amplification
