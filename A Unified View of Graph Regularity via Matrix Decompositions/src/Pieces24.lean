import Color24
noncomputable section
open scoped Classical
open Finset
namespace Wrap
variable {I U V : Type} [Fintype I] [Fintype U] [Fintype V]
variable {k : ℕ} (A : I → Box U V) {c : Finset I → Fin k} (hc : Proper (signatures A) c)
include hc

theorem obstruction_box (S : ↥(signatures A)) (j : Fin k) :
    ∃ e : Box U V, ∀ p, e.hit p ↔
      ∃ T ∈ signatures A, c T = j ∧ S.val ⊂ T ∧ T ⊆ active A p := by
  let F := ((signatures A).filter (fun T => c T = j)).filter (fun T => S.val ⊂ T)
  obtain ⟨i,hi⟩ := card_pos.mp ((realized A _).mp S.property).2
  have chain (P) (hp : P ∈ F) (T) (ht : T ∈ F) : P ⊆ T ∨ T ⊆ P :=
    color_laminar hc j P (mem_filter.mp hp).1 T (mem_filter.mp ht).1 i
      ((mem_filter.mp hp).2.1 hi) ((mem_filter.mp ht).2.1 hi)
  obtain ⟨e,he⟩ := chain_box A F chain
  refine ⟨e,fun p => ?_⟩
  rw [he]
  simp [F,and_assoc]

def forbidden (S : ↥(signatures A)) (j : Fin k) :=
  Classical.choose (obstruction_box A hc S j)

theorem keep (S : ↥(signatures A)) (p : U × V) :
    S.val ⊆ active A p ∧ (∀ j, ¬(forbidden A hc S j).hit p) ↔ S.val = active A p := by
  have h (j : Fin k) := Classical.choose_spec (obstruction_box A hc S j) p
  constructor
  · rintro ⟨hs,hn⟩
    by_contra he
    have hp := ((realized A _).mp S.property).2.trans_le (card_le_card hs)
    exact hn (c (active A p)) ((h _).mpr ⟨active A p,(realized _ _).mpr ⟨⟨p,rfl⟩,hp⟩,
      rfl,Finset.ssubset_iff_subset_ne.mpr ⟨hs,he⟩,Subset.rfl⟩)
  intro he
  refine ⟨he.subset,fun j hm => ?_⟩
  obtain ⟨T,_,_,ht,hs⟩ := (h j).mp hm
  exact ht.2 (hs.trans he.symm.subset)

abbrev BitKey (k : ℕ) := Fin k → Bool

def keyAt (S : ↥(signatures A)) (x : U) : BitKey k :=
  fun j => decide ((forbidden A hc S j).row x)

def piece (q : ↥(signatures A) × BitKey k) : Box U V :=
  let b := interBox A q.1.val (height A q.1.val)
  ⟨fun x => b.row x ∧ keyAt A hc q.1 x = q.2,
    fun y => b.col y ∧ ∀ j, q.2 j = true → ¬(forbidden A hc q.1 j).col y, b.c⟩

theorem hit_piece (q : ↥(signatures A) × BitKey k) (p : U × V) :
    (piece A hc q).hit p ↔ q.1.val = active A p ∧ keyAt A hc q.1 p.1 = q.2 := by
  rw [← keep A hc,← cover_iff A q.1.val (height A q.1.val)]
  constructor
  · rintro ⟨⟨hr,he⟩,hc',hn⟩
    refine ⟨⟨⟨hr,hc'⟩,fun j hj => hn j ?_ hj.2⟩,he⟩
    rw [← he]
    exact decide_eq_true hj.1
  · rintro ⟨⟨⟨hr,hc'⟩,hn⟩,he⟩
    refine ⟨⟨hr,he⟩,hc',fun j hj e => hn j ⟨?_,e⟩⟩
    rw [← he] at hj
    exact of_decide_eq_true hj

theorem unique_piece (p : U × V) : (active (piece A hc) p).card ≤ 1 := by
  rw [active,card_le_one]
  intro i hi j hj
  obtain ⟨a,b⟩ := (hit_piece A hc i p).mp (mem_filter.mp hi).2
  obtain ⟨d,e⟩ := (hit_piece A hc j p).mp (mem_filter.mp hj).2
  have t : i.1 = j.1 := Subtype.ext (a.trans d.symm)
  exact Prod.ext t (by rw [← b,← e,t])

theorem piece_sum (p : U × V) (g : ℝ → ℝ) (hg : g 0 = 0) :
    ∑ i, g ((piece A hc i).atP p) = g (value A p) := by
  have hv : value A p = height A (active A p) := by
    simp only [value,height,active,sum_filter,Box.atP]
  rw [hv]
  by_cases h : 0 < (active A p).card
  · let S : ↥(signatures A) := ⟨active A p,(realized A _).mpr ⟨⟨p,rfl⟩,h⟩⟩
    let q := (S,keyAt A hc S p.1)
    have hq : (piece A hc q).hit p := (hit_piece A hc q p).mpr ⟨rfl,rfl⟩
    rw [sum_eq_single q]
    · rw [Box.atP,ite_eq_left hq]; rfl
    · intro i _ hn
      have hh : ¬(piece A hc i).hit p := fun he => hn (card_le_one.mp
        (unique_piece A hc p) i (mem_filter.mpr ⟨mem_univ _,he⟩) q (mem_filter.mpr ⟨mem_univ _,hq⟩))
      rw [Box.atP,ite_eq_right hh,hg]
    · simp
  · have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero (le_of_not_gt h))
    rw [he,height,sum_empty,hg]
    apply sum_eq_zero
    intro q _
    have hh : ¬(piece A hc q).hit p := by
      intro hm
      have ht := ((realized A _).mp q.1.property).2
      rw [((hit_piece A hc q p).mp hm).1] at ht
      exact h ht
    rw [Box.atP,ite_eq_right hh,hg]

theorem colored :
    ∃ (J : Type) (_ : Fintype J) (B : J → Box U V),
      Fintype.card J ≤ 2*k*Fintype.card I*2^k ∧ value B = value A ∧
      (∀ p, (active B p).card ≤ 1) ∧
      ∀ (u : U → ℝ) (v : V → ℝ), ∑ j, vol u v (B j) =
        ∑ x, ∑ y, u x * v y * |value A (x,y)| := by
  refine ⟨↥(signatures A) × BitKey k,inferInstance,piece A hc,?_,?_,unique_piece A hc,?_⟩
  · have hs := color_size hc fun S h => ((realized A _).mp h).2
    simpa [BitKey] using Nat.mul_le_mul_right (2^k) hs
  · funext p
    exact piece_sum A hc p id rfl
  · intro u v
    rw [sum_vol]
    simp_rw [piece_sum A hc _ (fun z => |z|) abs_zero]
end Wrap
