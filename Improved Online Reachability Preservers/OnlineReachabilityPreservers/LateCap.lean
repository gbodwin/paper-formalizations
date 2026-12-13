import OnlineReachabilityPreservers.LatePairs
import OnlineReachabilityPreservers.LocalFullOnBaseCounting

/-! A base position determines a later branch reaching the middle path.
Use this bound on only the left factor in the off-base count. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Late
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {V I : Type*} [LinearOrder V] [Fintype V] [LinearOrder I] [Fintype I]

noncomputable def visits (paths : I → List V) (b : I) (h : ℕ) (i : I) :=
  ((paths i).toFinset \ (paths b).toFinset).sigma (listBranchesThrough paths b h)

noncomputable def lefts (paths : I → List V) (b : I) (h : ℕ) (i : I) :=
  (visits paths b h i).filter fun w => i < w.2.1

theorem reaches {paths : I → List V} {b : I} {h : ℕ} {i : I} {v : V} {l : I} {s : V}
    (m : Sigma.mk v (l,s) ∈ lefts paths b h i) :
    ListIntersectionChain paths b l i s v := by
  obtain ⟨on,late⟩ := mem_filter.mp m
  obtain ⟨hit,win⟩ := mem_sigma.mp on
  obtain ⟨vi,vb⟩ := mem_sdiff.mp hit
  have out : v ∉ paths b := fun e => vb (List.mem_toFinset.mpr e)
  obtain ⟨sb,sl,vl,le,_⟩ := mem_listBranchesThrough.mp win
  have strict : (paths l).idxOf s < (paths l).idxOf v :=
    lt_of_le_of_ne le fun eq => out ((List.idxOf_inj sl).mp eq ▸ sb)
  exact ⟨fun e => out (e.symm ▸ vl),fun e => vb (e.symm ▸ vi),late,sb,
    List.mem_toFinset.mp vi,sl,vl,strict⟩

theorem cap {paths : I → List V} (free : HalfBridgeFree (Before paths) 4)
    (unique : ∀ {i j x y}, i ≠ j → x ∈ paths i → x ∈ paths j → y ∈ paths i → y ∈ paths j → x = y)
    (b : I) (h : ℕ) (i : I) :
    (lefts paths b h i).card ≤ (paths b).length := by
  refine le_trans ?_ (List.toFinset_card_le (paths b))
  apply card_le_card_of_injOn (fun w => w.2.2)
  · rintro ⟨v,l,s⟩ m
    exact List.mem_toFinset.mpr (reaches m).on_left
  rintro ⟨v,l,s⟩ m ⟨v',l',s'⟩ m' eq
  change s = s' at eq
  subst s'
  have one := reaches m
  have two := reaches m'
  have same := lemma24_list_left_injective free one two
  subst l'
  obtain rfl := unique one.right_earlier.ne one.on_right one.middle_step.2.1
    two.on_right two.middle_step.2.1
  rfl

noncomputable def off (paths : I → List V) (b : I) (h : ℕ) :=
  (tuples paths b h).filter fun w => w.y ∉ paths b

theorem both (paths : I → List V) (b : I) (h : ℕ) :
    (tuples paths b h).card ≤ (off paths b h).card + (listFullOnBaseBranchTuples paths b h).card := by
  classical
  have split := card_filter_add_card_filter_not (s := tuples paths b h) (fun w => w.y ∈ paths b)
  rw [←split,add_comm]
  refine Nat.add_le_add le_rfl (card_le_card ?_)
  intro t ht
  obtain ⟨inside,on⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨listBranchTuples_subset_full paths b h (mem_filter.mp inside).1,on⟩

theorem weighted {paths : I → List V} (free : HalfBridgeFree (Before paths) 4)
    (unique : ∀ {i j x y}, i ≠ j → x ∈ paths i → x ∈ paths j → y ∈ paths i → y ∈ paths j → x = y)
    (b : I) (h L : ℕ) (length : (paths b).length ≤ L) :
    (off paths b h).card ≤ ∑ i,
      let W := ∑ v ∈ (paths i).toFinset \ (paths b).toFinset, (listBranchesThrough paths b h v).card
      min L W * W := by
  classical
  let tupleOf (w : (Σ _ : V, I × V) × (Σ _ : V, I × V)) : BranchTuple V I :=
    ⟨w.1.2.1, w.2.2.1, w.1.2.2, w.2.2.2, w.1.1, w.2.1⟩
  let candidates (i : I) := (lefts paths b h i ×ˢ visits paths b h i).image tupleOf
  have sub : off paths b h ⊆ univ.biUnion candidates := by
    intro w hw
    obtain ⟨hq,outside_y⟩ := mem_filter.mp hw
    obtain ⟨stored,i,mid,late⟩ := mem_filter.mp hq
    obtain ⟨left,right,outside_x,_⟩ := mem_listBranchTuples.mp stored
    have hx : Sigma.mk w.x (w.left, w.leftStart) ∈ visits paths b h i := mem_sigma.mpr
      ⟨mem_sdiff.mpr ⟨List.mem_toFinset.mpr mid.middle_step.1, fun on => outside_x (List.mem_toFinset.mp on)⟩,
        mem_listBranchesThrough.mpr left⟩
    have hy : Sigma.mk w.y (w.right, w.rightStart) ∈ visits paths b h i := mem_sigma.mpr
      ⟨mem_sdiff.mpr ⟨List.mem_toFinset.mpr mid.middle_step.2.1, fun on => outside_y (List.mem_toFinset.mp on)⟩,
        mem_listBranchesThrough.mpr right⟩
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_image.mpr
      ⟨(⟨w.x, (w.left, w.leftStart)⟩, ⟨w.y, (w.right, w.rightStart)⟩),
        mem_product.mpr ⟨mem_filter.mpr ⟨hx,late⟩,hy⟩, by cases w; rfl⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum ?_))
  intro i _
  refine card_image_le.trans ?_
  rw [card_product]
  have small : (lefts paths b h i).card ≤ (visits paths b h i).card := card_filter_le _ _
  have c := le_min ((cap free unique b h i).trans length) small
  unfold visits at c ⊢
  rw [card_sigma] at c ⊢
  exact Nat.mul_le_mul_right _ c

end OnlineReachabilityPreservers.Late
