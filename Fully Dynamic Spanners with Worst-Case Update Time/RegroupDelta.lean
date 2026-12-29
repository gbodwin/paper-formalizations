import RegroupLayout
namespace DynamicSpanners.Regroup
open Finset
variable {V : Type*} [LinearOrder V]

/-- One slot insertion. Its reverse costs exactly the same allowance. -/
theorem appendAtom (f : ℕ → V) (m K j : ℕ) (x : V) :
    blockAt K (Function.update f m x) (m+1) j =
      if m/K = j then insert x (blockAt K f m j) else blockAt K f m j := by
  have same : ((range m).filter fun i => i/K=j).image (Function.update f m x) =
      blockAt K f m j := image_congr fun i h =>
    Function.update_of_ne (mem_range.mp (mem_filter.mp h).1).ne ..
  unfold blockAt at *
  rw [range_add_one,filter_insert]
  split <;> simp [same]

theorem removeLast (f : ℕ → V) (m K j : ℕ) :
    blockAt K f (m+1) j =
      if m/K = j then insert (f m) (blockAt K f m j) else blockAt K f m j := by
  unfold blockAt
  rw [range_add_one,filter_insert]
  split <;> simp

/-- Swap with the final position after removing it. This changes at most
two memberships in one block, in addition to the preceding removal. -/
theorem moveAtom (f : ℕ → V) {i m : ℕ} (le : i ≤ m) (K j : ℕ) :
    let H := (((range m).erase i).filter fun t => t/K = j).image f
    blockAt K f m j = (if i<m ∧ i/K=j then insert (f i) H else H) ∧
    blockAt K (pull f i (m+1)) m j =
      (if i<m ∧ i/K=j then insert (f m) H else H) := by
  intro H
  have same : (((range m).erase i).filter fun t => t/K=j).image (pull f i (m+1)) = H := by
    apply image_congr
    intro a h
    exact Function.update_of_ne (mem_erase.mp (mem_filter.mp h).1).1 ..
  have atI : pull f i (m+1) i = f m := by simp [pull]
  rcases le.eq_or_lt with rfl|lt
  · have er : (range i).erase i = range i := erase_eq_of_notMem (by simp)
    simp only [lt_self_iff_false,false_and,ite_false]
    refine ⟨by unfold H; rw [er];rfl,?_⟩
    rw [er] at same
    exact same
  have once (g : ℕ → V) : blockAt K g m j =
      ((insert i ((range m).erase i)).filter fun t => t/K=j).image g := by
    rw [insert_erase (mem_range.mpr lt)];rfl
  rw [once f,once (pull f i (m+1)),filter_insert]
  by_cases h : i/K=j <;> simp [lt,h,atI,same,H]

theorem prefixAtom (X : Finset V) (u x : V) (d : ℕ) :
    edits (addr u (first d X)) (addr u (first d (insert x X))) ≤ 2 := by
  have h := first_delta (subset_insert x X) d
  have small : (insert x X \ X).card ≤ 1 := by
    apply (card_le_card (show insert x X \ X ⊆ {x} by
      intro a h; simp at h; simp; grind)).trans
    simp
  have lift (A B : Finset V) : (addr u A \ addr u B).card ≤ (A \ B).card := by
    apply le_trans _ (card_image_le (s := A \ B) (f := (u, ·)))
    apply card_le_card
    rintro ⟨a,b⟩ h
    simp [addr] at h ⊢
    grind
  exact Nat.add_le_add ((lift ..).trans (h.2.trans small)) ((lift ..).trans (h.1.trans small))

/-- The row labels of all old incidences stay fixed off the palette.
When marked, inspecting the whole larger row suffices. -/
theorem inspect (X S : Finset V) (x : V) (K : ℕ) (cap : (insert x X).card ≤ K) :
    let work := if x ∈ S then insert x X else {x}
    work.card ≤ 1+(if x ∈ S then K else 0) ∧
    ∀ v ∉ work, (v ∈ X ↔ v ∈ insert x X) ∧
      (v ∈ X → lamp S X = lamp S (insert x X)) := by
  by_cases h : x ∈ S
  · simp only [h,ite_true]
    refine ⟨by omega,?_⟩
    intro v n
    have a : v ∉ X := fun m => n (mem_insert_of_mem m)
    simp [a,n]
  · have eq : insert x X ∩ S = X ∩ S := by ext; simp; grind
    simp only [h,ite_false]
    refine ⟨by simp,?_⟩
    intro v n
    have ne := mem_singleton.not.mp n
    simp [ne,lamp,eq]

end DynamicSpanners.Regroup
