import Hierarchy.Expansion
set_option autoImplicit false
namespace Hierarchy.Upper
open scoped Classical
open Finset
noncomputable section
variable {V : Type} [Fintype V] {G : Graph V} {γ t i : ℕ} {W : Finset V} {A : Set V}

def loose (G : Graph V) (A : Set V) (γ : ℕ) (W : Finset V) :=
  (W ×ˢ W).filter fun p => G.adj p.1 p.2 ∧ ¬Access G A γ p.1

omit [Fintype V] in
theorem loose_mem {x y : V} : (x,y) ∈ loose G A γ W ↔
    (x ∈ W ∧ y ∈ W) ∧ G.adj x y ∧ ¬Access G A γ x := by
  simp [loose]

omit [Fintype V] in
theorem erase_loose (x : V) :
    (loose G A γ W).card ≤ (loose G A γ (W.erase x)).card + 2*(nbr G W x).card := by
  let L := (nbr G W x).image (fun y => (x,y))
  let R := (nbr G W x).image (fun y => (y,x))
  have inc : loose G A γ W ⊆ loose G A γ (W.erase x) ∪ (L ∪ R) := by
    rintro ⟨a,b⟩ m
    obtain ⟨⟨ma,mb⟩,e,n⟩ := loose_mem.mp m
    by_cases ha : a = x
    · subst a
      exact mem_union_right _ (mem_union_left _ (mem_image.mpr
        ⟨b,mem_filter.mpr ⟨mb,e⟩,rfl⟩))
    by_cases hb : b = x
    · subst b
      exact mem_union_right _ (mem_union_right _ (mem_image.mpr
        ⟨a,mem_filter.mpr ⟨ma,G.symm e⟩,rfl⟩))
    exact mem_union_left _ (loose_mem.mpr ⟨⟨mem_erase.mpr ⟨ha,ma⟩,
      mem_erase.mpr ⟨hb,mb⟩⟩,e,n⟩)
  apply (card_le_card inc).trans
  apply (card_union_le _ _).trans
  rw [two_mul]
  exact Nat.add_le_add_left ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le)) _

theorem dense (h : Girth G γ) (hg : 0 < γ) (deg : ∀ y ∈ W, t+γ ≤ (nbr G W y).card)
    (A : Set V) : (loose G A γ W).card*t^(γ-1) ≤ (pairs G Set.univ A).card := by
  let rows (x : V) := univ.filter fun y => (x,y) ∈ pairs G Set.univ A
  let cols (x : V) := univ.filter fun y => (x,y) ∈ loose G A γ W
  have bound (x : V) : (cols x).card*t^(γ-1) ≤ (rows x).card := by
    by_cases ha : Access G A γ x
    · have emp : cols x = ∅ := by
        ext y
        simp [cols,loose_mem,ha]
      simp [emp]
    have inc : cols x ⊆ nbr G W x := by
      intro y m
      obtain ⟨⟨_,my⟩,e,_⟩ := loose_mem.mp (mem_filter.mp m).2
      exact mem_filter.mpr ⟨my,e⟩
    apply (Nat.mul_le_mul_right _ (card_le_card inc)).trans
    apply (volume h deg x (show γ-1 < γ by omega)).trans
    apply card_le_card
    intro y m
    obtain ⟨p,_,l⟩ := (mem_filter.mp m).2
    have near : Near G y x γ := ⟨_,fromMathlib p,by omega⟩
    have f (B : Set V) (hx : x ∈ B) (hy : y ∈ B) : (x,y) ∈ pairs G B A :=
      mem_filter.mpr ⟨mem_univ _,hx,hy,γ,near.flip,ha⟩
    exact mem_filter.mpr ⟨mem_univ _,f _ trivial trivial⟩
  have eq (E : Edges V) : E.card = ∑ x : V, (univ.filter fun y => (x,y) ∈ E).card := by
    calc
      E.card = ∑ p : V × V, if p ∈ E then 1 else 0 := by simp
      _ = _ := by rw [Fintype.sum_prod_type]; simp
  rw [eq,eq (pairs G Set.univ A),sum_mul]
  exact sum_le_sum fun x _ => bound x

theorem prune (h : Girth G γ) (hg : 0 < γ) (A : Set V)
    (budget : (pairs G Set.univ A).card ≤ Fintype.card V * t^γ) (ht : 0 < t)
    (W : Finset V) : (loose G A γ W).card ≤ Fintype.card V*t + 2*(t+γ)*W.card := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    by_cases hd : ∀ x ∈ W, t+γ ≤ (nbr G W x).card
    · apply le_trans _ (Nat.le_add_right _ _)
      apply Nat.le_of_mul_le_mul_right _ (show 0 < t^(γ-1) by positivity)
      rw [mul_assoc (Fintype.card V),← pow_succ',Nat.sub_add_cancel hg]
      exact (dense h hg hd A).trans budget
    push Not at hd
    obtain ⟨x,m,e⟩ := hd
    have g := ih _ (erase_ssubset m)
    have eq := card_erase_add_one m
    exact (erase_loose x).trans (by linarith [congrArg (2*(t+γ)*·) eq])
end
end Hierarchy.Upper
