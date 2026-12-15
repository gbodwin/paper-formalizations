import OnlineReachabilityPreservers.RungsLevels
import OnlineReachabilityPreservers.CrestCut

/-! A chain of depth d has a certificate of exactly d times t positions. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Rungs
open Finset Crest
variable {n p L t a d : ℕ} {rows : Fin p → List (Fin n)} {S T : Finset (Cell n p)}

theorem Chain.mono {I : Type*} {H : I → ℕ} {A B : I → Finset ℕ}
    (c : Chain H A t a d) (sub : ∀ i, A i ⊆ B i) : Chain H B t a d := by
  induction d generalizing a with
  | zero => trivial
  | succ d ih =>
    obtain ⟨i,lt,count,rest⟩ := c
    exact ⟨i,lt,count.trans (card_le_card (filter_subset_filter _ (sub i))),ih rest⟩

noncomputable def score (rows : Fin p → List (Fin n)) (L : ℕ) (v : Cell n p) :=
  rowScoreLevel rows v.1 L v.2 - 1

def Trace (rows : Fin p → List (Fin n)) (L t a d : ℕ) (S : Finset (Cell n p)) :=
  Chain (ceiling rows L) (levels rows L (fiber S)) t a d

theorem Trace.mono (c : Trace rows L t a d S) (sub : S ⊆ T) :
    Trace rows L t a d T := by
  refine Chain.mono c (fun i => image_subset_image ?_)
  exact fun _ h => fiber_mem.mpr (sub (fiber_mem.mp h))

theorem Trace.distinct (c : Trace rows L t a d S) :
    d*t ≤ ((S.image (score rows L)).filter (a < ·)).card := by
  refine Chain.supply (bounded rows L (fiber S)) ?_ c
  intro i g m
  obtain ⟨x,hx,rfl⟩ := mem_image.mp m
  exact mem_image.mpr ⟨(i,x),fiber_mem.mp hx,rfl⟩

theorem Trace.size (c : Trace rows L t a d S) : d*t ≤ S.card :=
  c.distinct.trans ((card_le_card (filter_subset ..)).trans card_image_le)

/-- Choose one incidence per required level on one row. -/
theorem choose_positions {i : Fin p}
    (h : t ≤ ((levels rows L (fiber S) i).filter (a < ·)).card) :
    ∃ U ⊆ S, U.card ≤ t ∧ t ≤ ((levels rows L (fiber U) i).filter (a < ·)).card := by
  classical
  obtain ⟨G,sub,count⟩ := exists_subset_card_eq h
  have pick (g : G) : ∃ x, (i,x) ∈ S ∧ rowScoreLevel rows i L x - 1 = g.val := by
    obtain ⟨x,hx,eq⟩ := mem_image.mp (mem_filter.mp (sub g.property)).1
    exact ⟨x,fiber_mem.mp hx,eq⟩
  choose x on rank using pick
  let U := univ.image fun g : G => (i,x g)
  refine ⟨U,image_subset_iff.mpr (fun g _ => on g),card_image_le.trans (by simp [count]),?_⟩
  apply count.symm.le.trans
  apply card_le_card
  intro g hg
  let z : G := ⟨g,hg⟩
  exact mem_filter.mpr ⟨mem_image.mpr ⟨x z,fiber_mem.mpr
    (mem_image.mpr ⟨z,mem_univ _,rfl⟩),rank z⟩,(mem_filter.mp (sub hg)).2⟩

theorem Trace.extract (c : Trace rows L t a d S) :
    ∃ U ⊆ S, U.card = d*t ∧ Trace rows L t a d U := by
  induction d generalizing a with
  | zero => exact ⟨∅,empty_subset _,by simp,trivial⟩
  | succ d ih =>
    obtain ⟨i,lt,many,rest⟩ := c
    obtain ⟨U,us,cu,head⟩ := choose_positions many
    obtain ⟨V,vs,cv,tail⟩ := ih rest
    have new : Trace rows L t a (d+1) (V ∪ U) := by
      refine ⟨i,lt,head.trans (card_le_card (filter_subset_filter _ (image_subset_image ?_))),
        tail.mono subset_union_left⟩
      exact fun _ h => fiber_mem.mpr (mem_union_right _ (fiber_mem.mp h))
    refine ⟨_,union_subset vs us,le_antisymm ?_ new.size,new⟩
    exact (card_union_le V U).trans ((Nat.add_le_add cv.le cu).trans_eq (Nat.succ_mul d t).symm)

end OnlineReachabilityPreservers.Rungs
