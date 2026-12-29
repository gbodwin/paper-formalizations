import DynamicSpanners.Threshold
import DynamicSpanners.PairIndex
namespace DynamicSpanners
open Finset

variable {V : Type*} [LinearOrder V] [Fintype V]

def delta {I : Type*} [DecidableEq I] (x y : Finset I) := (x \ y).card + (y \ x).card

theorem bounded_delta {I : Type*} [DecidableEq I] {x y a b : Finset I}
    (h : x \ y ⊆ a) (k : y \ x ⊆ b) : delta x y ≤ a.card + b.card :=
  Nat.add_le_add (card_le_card h) (card_le_card k)

theorem union_delta {I : Type*} [DecidableEq I] (a b c d : Finset I) :
    delta (a ∪ b) (c ∪ d) ≤ delta a c + delta b d := by
  have one (i j k l : Finset I) :
      ((i ∪ j) \ (k ∪ l)).card ≤ (i \ k).card + (j \ l).card := by
    apply le_trans _ (card_union_le ..)
    apply card_le_card
    intro x
    simp only [mem_sdiff,mem_union]
    grind
  unfold delta
  have h := one a b c d
  have k := one c d a b
  omega

theorem changed {I J : Type*} [DecidableEq J] (s t : Finset I) (f g : I → Finset J)
    (a : ∀ i, (f i).card ≤ 1) (b : ∀ i, (g i).card ≤ 1)
    (same : ∀ i ∈ s, i ∉ t → f i = g i) :
    delta (s.biUnion f) (s.biUnion g) ≤ 2*t.card := by
  have sub (f g : I → Finset J) (h : ∀ i ∈ s, i ∉ t → f i = g i) :
      s.biUnion f \ s.biUnion g ⊆ t.biUnion f := by
    intro x hx
    obtain ⟨fx,gx⟩ := mem_sdiff.mp hx
    obtain ⟨i,hi,m⟩ := mem_biUnion.mp fx
    by_cases it : i ∈ t
    · exact mem_biUnion.mpr ⟨i,it,m⟩
    · exact False.elim (gx (mem_biUnion.mpr ⟨i,hi,h i hi it ▸ m⟩))
  apply (bounded_delta (sub _ _ same) (sub _ _ fun i hi no => (same i hi no).symm)).trans
  rw [Nat.two_mul]
  exact Nat.add_le_add (by simpa using unionBound t f 1 fun i _ => a i)
    (by simpa using unionBound t g 1 fun i _ => b i)

theorem star_delta (G : Graph V) (S : Finset V) (u v : V) :
    delta (stars G S) (stars (insert (u,v) G) S) ≤ 4 := by
  let H := insert (u,v) G
  let f := fun (g : Graph V) x => (centers g S x).image (x, ·)
  have sm (g : Graph V) (x : V) : (f g x).card ≤ 1 :=
    card_image_le.trans (centers_size ..)
  have h := changed univ {u,v} (f G) (f H) (sm G) (sm H) fun x _ no => by
    unfold f H
    rw [centers_stable G S no]
  have pair : ({u,v} : Finset V).card ≤ 2 := (card_insert_le ..).trans (by simp)
  exact h.trans (Nat.mul_le_mul_left _ pair)

theorem records_delta (G : Graph V) (S : Finset V) {u v : V} {W : ℕ}
    (deg : Degree (insert (u,v) G) W) :
    delta (records G S G) (records (insert (u,v) G) S (insert (u,v) G)) ≤ 4*W := by
  let H := insert (u,v) G
  let work := scan H u v
  have h : records G S G \ records H S H ⊆ records G S work := by
    rintro ⟨p,e⟩ a
    obtain ⟨x,y⟩ := mem_sdiff.mp a
    by_contra z
    have b := record_patch G S u v
    exact y (b ▸ mem_union.mpr (.inl (mem_sdiff.mpr ⟨x,z⟩)))
  have k : records H S H \ records G S G ⊆ records H S work := by
    intro pair a
    obtain ⟨x,y⟩ := mem_sdiff.mp a
    have b : (records G S G \ records G S work) ∪ records H S work = records H S H :=
      record_patch G S u v
    rw [← b] at x
    exact (mem_union.mp x).resolve_left fun e => y (mem_sdiff.mp e).1
  exact (bounded_delta h k).trans (record_cost S deg)

theorem three_delta (G : Graph V) (S : Finset V) {u v : V} {W : ℕ}
    (deg : Degree (insert (u,v) G) W) :
    edits (A3 G S) (A3 (insert (u,v) G) S) ≤ 4 + 8*W := by
  let H := insert (u,v) G
  have a := changed (S ×ˢ univ) (touched G S u v) (fun p => pick (incoming G S p))
    (fun p => pick (incoming H S p)) (fun _ => pick_one _) (fun _ => pick_one _)
    (fun _ _ no => congrArg pick (incoming_stable no).symm)
  have b := touched_size S deg
  exact (union_delta (stars G S) _ (stars H S) _).trans
    (Nat.add_le_add (star_delta G S u v) (a.trans (by omega)))

end DynamicSpanners
