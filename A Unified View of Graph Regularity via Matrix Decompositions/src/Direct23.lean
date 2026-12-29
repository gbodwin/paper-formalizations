import Laminar23
noncomputable section
open scoped Classical
open Finset Real
namespace Wrap
variable {I U V : Type} [Fintype I] [Fintype U] [Fintype V]

def signatures (A : I → Box U V) : Finset (Finset I) :=
  (univ.image (active A)).filter fun S => 0 < S.card

theorem realized (A : I → Box U V) (S : Finset I) :
    S ∈ signatures A ↔ (∃ p, active A p = S) ∧ 0 < S.card := by
  simp [signatures]

theorem how_many (A : I → Box U V) (h : Laminar (signatures A)) :
    (signatures A).card ≤ 2 * Fintype.card I := by
  let F := (signatures A).filter (fun S => 1 < S.card)
  let T := univ.image (fun i : I => ({i} : Finset I))
  have hf : Laminar F := fun S hs P hp =>
    h S (mem_filter.mp hs).1 P (mem_filter.mp hp).1
  have hn : F.card ≤ Fintype.card I := by
    rw [← card_univ]
    exact Laminar.count univ _ hf fun S hs => ⟨(mem_filter.mp hs).2,subset_univ _⟩
  have ht : T.card ≤ Fintype.card I := card_image_le
  have sub : signatures A ⊆ F ∪ T := by
    intro S hs
    by_cases e : 1 < S.card
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hs,e⟩))
    have := ((realized A S).mp hs).2
    obtain ⟨i,hS⟩ := card_eq_one.mp (show S.card = 1 by omega)
    exact mem_union.mpr (.inr (mem_image.mpr ⟨i,mem_univ _,hS.symm⟩))
  have := (card_le_card sub).trans (card_union_le F T)
  omega

theorem exact_cut (A : I → Box U V) (hl : Laminar (signatures A))
    (S : ↥(signatures A)) :
    ∃ e : Box U V, ∀ p, S.val ⊆ active A p ∧ ¬e.hit p ↔ S.val = active A p := by
  let F := (signatures A).filter (fun T => S.val ⊂ T)
  have hc := ((realized A _).mp S.property).2
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.val.card by omega)
  have chain (P) (hp : P ∈ F) (T) (ht : T ∈ F) : P ⊆ T ∨ T ⊆ P :=
    hl P (mem_filter.mp hp).1 T (mem_filter.mp ht).1 i
      ((mem_filter.mp hp).2.1 hi) ((mem_filter.mp ht).2.1 hi)
  obtain ⟨e,he⟩ := chain_box A F chain
  refine ⟨e,fun p => ?_⟩
  rw [he]
  constructor
  · rintro ⟨hs,h⟩
    by_contra hn
    have he' := hc.trans_le (card_le_card hs)
    exact h ⟨active A p,mem_filter.mpr ⟨(realized A _).mpr ⟨⟨p,rfl⟩,he'⟩,
      Finset.ssubset_iff_subset_ne.mpr ⟨hs,hn⟩⟩,Subset.rfl⟩
  · intro h
    refine ⟨h.subset,?_⟩
    rintro ⟨T,hT,ht⟩
    exact (mem_filter.mp hT).2.2 (ht.trans h.symm.subset)
def direct (A : I → Box U V) (h : Laminar (signatures A))
    (k : ↥(signatures A) × Bool) :=
  remove (interBox A k.1.val (height A k.1.val)) (Classical.choose (exact_cut A h k.1)) k.2

theorem direct_eval (A : I → Box U V) (h : Laminar (signatures A)) (p : U × V)
    (g : ℝ → ℝ) (hg : g 0 = 0) :
    ∑ k, g ((direct A h k).atP p) = if (active A p).card ≤ 0 then 0 else g (value A p) := by
  have hv : value A p = height A (active A p) := by
    simp only [value,height,active,sum_filter,Box.atP]
  rw [Fintype.sum_prod_type,hv]
  calc
    _ = ∑ S : ↥(signatures A), if S.val = active A p then g (height A S.val) else 0 := by
      apply sum_congr rfl
      intro S _
      have e := remove_sum (interBox A S.val (height A S.val))
        (Classical.choose (exact_cut A h S)) p g hg
      simp only [cover_iff,Classical.choose_spec (exact_cut A h S) p] at e
      exact e
    _ = _ := by
      by_cases hp : (active A p).card ≤ 0
      · rw [ite_eq_left hp]
        apply sum_eq_zero
        intro S _
        have hn : S.val ≠ active A p := by
          intro he
          have hc := ((realized A _).mp S.property).2
          rw [he] at hc
          exact hc.not_ge hp
        exact ite_eq_right hn
      · let S : ↥(signatures A) :=
          ⟨active A p,(realized A _).mpr ⟨⟨p,rfl⟩,lt_of_not_ge hp⟩⟩
        rw [ite_eq_right hp,sum_eq_single S]
        · simp [S]
        · intro T _ hne
          exact ite_eq_right fun e => hne (Subtype.ext e)
        · simp

theorem direct_sum (A : I → Box U V) (h : Laminar (signatures A))
    (p : U × V) (g : ℝ → ℝ) (hg : g 0 = 0) :
    ∑ k, g ((direct A h k).atP p) = g (value A p) := by
  rw [direct_eval _ _ _ g hg]
  split
  next he =>
    have e := card_eq_zero.mp (Nat.eq_zero_of_le_zero he)
    have hv : value A p = height A (active A p) := by
      simp only [value,height,active,sum_filter,Box.atP]
    rw [hv,e,height,sum_empty,hg]
  next => rfl

theorem disjoint_pieces (A : I → Box U V) (h : Laminar (signatures A)) :
    ∀ p, (active (direct A h) p).card ≤ 1 := by
  intro p
  rw [active,card_filter,Fintype.sum_prod_type]
  calc
    _ = ∑ S : ↥(signatures A), if S.val = active A p then (1:ℕ) else 0 := by
      apply sum_congr rfl
      intro S _
      have e := remove_count (interBox A S.val (height A S.val))
        (Classical.choose (exact_cut A h S)) p
      simp only [cover_iff,Classical.choose_spec (exact_cut A h S) p] at e
      exact e
    _ ≤ 1 := by
      rw [← card_filter,card_le_one]
      intro i hi j hj
      exact Subtype.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)

theorem direct_identity (u : U → ℝ) (v : V → ℝ) (A : I → Box U V)
    (h : Laminar (signatures A)) :
    ∑ k, vol u v (direct A h k) = ∑ x, ∑ y, u x * v y * |value A (x,y)| := by
  rw [sum_vol]
  simp_rw [direct_sum A h _ (fun x => |x|) abs_zero]

theorem direct_result (A : I → Box U V) (h : Laminar (signatures A)) :
    ∃ (J : Type) (_ : Fintype J) (B : J → Box U V),
      Fintype.card J ≤ 4 * Fintype.card I ∧ value B = value A ∧
      (∀ p, (active B p).card ≤ 1) ∧
      ∀ (u : U → ℝ) (v : V → ℝ), ∑ j, vol u v (B j) =
        ∑ x, ∑ y, u x * v y * |value A (x,y)| := by
  refine ⟨↥(signatures A) × Bool,inferInstance,direct A h,?_,?_,disjoint_pieces A h,
    fun u v => direct_identity u v A h⟩
  · rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_bool]
    have := how_many A h
    omega
  · funext p
    exact direct_sum A h p id rfl
end Wrap
