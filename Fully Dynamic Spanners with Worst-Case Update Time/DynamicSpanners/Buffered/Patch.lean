import DynamicSpanners.Buffered.Shared
namespace DynamicSpanners.Buffered
open Finset

variable {V : Type*} [LinearOrder V] [Fintype V]

def reconsider (W : ℕ) (H L : Finset V) (g : Graph V) (e : V × V) :=
  ({e.1,e.2} : Finset V).filter fun v => color W H L g v ≠ color W H L (insert e g) v

def incident (g : Graph V) (v : V) :=
  ((nbr g v).image (v, ·)) ∪ ((nbr g v).image (·, v))

def review (W : ℕ) (H L : Finset V) (g : Graph V) (e : V × V) :=
  insert e ((reconsider W H L g e).biUnion (incident (insert e g)))

variable {W : ℕ} {H L : Finset V} {g : Graph V} {e : V × V} {v : V}

theorem moved (h : color W H L g v ≠ color W H L (insert e g) v) :
    v ∈ reconsider W H L g e := by
  refine mem_filter.mpr ⟨?_,h⟩
  by_contra no
  obtain ⟨u,w⟩ := e
  simp at no
  have eq : nbr (insert (u,w) g) v = nbr g v := by ext; simp [nbr,no.1,no.2]
  exact h (by simp only [color,centers,palette,eq])

theorem moving_degree (h : v ∈ reconsider W H L g e) (no : e.1 ∉ H ∧ e.2 ∉ H) :
    (nbr (insert e g) v).card ≤ W+1 := by
  have small : (nbr g v).card ≤ W := by
    by_contra! big
    have sub : nbr g v ⊆ nbr (insert e g) v :=
      fun _ m => mem_nbr.mpr (Sub.of_subset (subset_insert _ _) (mem_nbr.mp m))
    have b := big.trans_le (card_le_card sub)
    have eq : nbr (insert e g) v ∩ H = nbr g v ∩ H := by
      obtain ⟨x,y⟩ := e
      ext i
      simp only [mem_inter,mem_nbr,Adj,mem_insert,Prod.mk.injEq] at *
      grind
    apply (mem_filter.mp h).2
    simp only [color,palette,b,big,ite_true,centers,eq]
  obtain ⟨u,w⟩ := e
  have sub : nbr (insert (u,w) g) v ⊆ insert (if v = u then w else u) (nbr g v) := by
    intro i
    simp only [mem_nbr,Adj,mem_insert,Prod.mk.injEq]
    split <;> grind
  exact (card_le_card sub).trans ((card_insert_le ..).trans (Nat.succ_le_succ small))

theorem review_size (W k : ℕ) (xs : List V) (L : Finset V) (g : Graph V) (e : V × V) :
    (review W (sample k xs) L g e).card ≤ 4*(W+1+spike k e xs)+1 := by
  let H := sample k xs
  let R := reconsider W H L g e
  let m := W+1+spike k e xs
  have r : R.card ≤ 2 :=
    (card_le_card (filter_subset ..)).trans ((card_insert_le ..).trans (by simp))
  have a (v) (h : v ∈ R) : (incident (insert e g) v).card ≤ 2*m := by
    have n : (nbr (insert e g) v).card ≤ m := by
      by_cases yes : marked k e xs
      · unfold m spike
        rw [ite_eq_left yes]
        exact (card_le_univ _).trans (Nat.le_add_left ..)
      · exact (moving_degree h (not_or.mp yes)).trans (Nat.le_add_right ..)
    rw [Nat.two_mul]
    exact (card_union_le ..).trans (Nat.add_le_add (card_image_le.trans n) (card_image_le.trans n))
  exact (card_insert_le ..).trans (Nat.succ_le_succ ((unionBound R _ (2*m) a).trans
    ((Nat.mul_le_mul_right _ r).trans (le_of_eq (by unfold m; ring)))))

def index (W : ℕ) (H L : Finset V) (g work : Graph V) :=
  work.biUnion fun f => if f ∈ g then
    ((color W H L g f.1) ×ˢ (color W H L g f.2)).image (·,f)
    else ∅

theorem index_bound (W : ℕ) (H L : Finset V) (g work : Graph V) :
    (index W H L g work).card ≤ work.card := by
  conv => rhs; rw [← Nat.mul_one work.card]
  apply unionBound
  intro f _
  split
  · apply card_image_le.trans
    rw [card_product]
    exact Nat.mul_le_mul (centers_size ..) (centers_size ..)
  · simp

theorem index_mem {p f : V × V} {work : Graph V} :
    (p,f) ∈ index W H L g work ↔ f ∈ work ∧ f ∈ bucket W H L g p := by
  constructor
  · intro a
    obtain ⟨y,b,c⟩ := mem_biUnion.mp a
    split at c
    next yes =>
      obtain ⟨q,z,eq⟩ := mem_image.mp c
      cases eq
      exact ⟨b,mem_filter.mpr ⟨yes,mem_product.mp z⟩⟩
    next => simp at c
  · rintro ⟨a,b⟩
    obtain ⟨m,j⟩ := mem_filter.mp b
    refine mem_biUnion.mpr ⟨_,a,?_⟩
    rw [ite_eq_left m]
    exact mem_image.mpr ⟨p,mem_product.mpr j,rfl⟩

theorem untouched {p f : V × V} (no : f ∉ review W H L g e) :
    f ∈ bucket W H L (insert e g) p ↔ f ∈ bucket W H L g p := by
  have ne : f ≠ e := fun eq => no (mem_insert.mpr (.inl eq))
  by_cases yes : f ∈ g
  · have h : f.2 ∈ nbr (insert e g) f.1 := mem_nbr.mpr (.inl (mem_insert_of_mem yes))
    have r : f.1 ∈ nbr (insert e g) f.2 := mem_nbr.mpr (.inr (mem_insert_of_mem yes))
    have a : color W H L g f.1 = color W H L (insert e g) f.1 := by
      by_contra m
      exact no (mem_insert_of_mem (mem_biUnion.mpr ⟨_,moved m,mem_union.mpr
        (.inl (mem_image.mpr ⟨_,h,rfl⟩))⟩))
    have b : color W H L g f.2 = color W H L (insert e g) f.2 := by
      by_contra m
      exact no (mem_insert_of_mem (mem_biUnion.mpr ⟨_,moved m,mem_union.mpr
        (.inr (mem_image.mpr ⟨_,r,rfl⟩))⟩))
    simp [bucket,yes,a,b]
  · simp [bucket,yes,ne]

theorem patch (W : ℕ) (H L : Finset V) (g : Graph V) (e : V × V) :
    let r := review W H L g e
    let h := insert e g
    (index W H L g g \ index W H L g r) ∪ index W H L h r = index W H L h h ∧
    (index W H L h h \ index W H L h r) ∪ index W H L g r = index W H L g g := by
  dsimp only
  constructor <;> ext ⟨p,f⟩ <;> simp only [mem_union,mem_sdiff,index_mem] <;>
    by_cases m : f ∈ review W H L g e
  all_goals
    first | rw [untouched (p := p) m] | skip
    simp only [bucket,mem_filter,mem_insert]
    grind [review]

end DynamicSpanners.Buffered
