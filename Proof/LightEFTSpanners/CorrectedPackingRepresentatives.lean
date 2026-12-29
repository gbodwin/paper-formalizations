import LightEFTSpanners.CorrectedPackingContraction

/-! Select component representatives by ordinary connectivity. Contract
the block, and after solving the smaller network restore its colored
edges. The target here is connectivity. Forest pruning is separate. -/
namespace LightEFTSpanners.Pack
open Finset
variable {V E : Type*} {n k : ℕ}

def root (G : Net (Fin n) E) (B : Finset E) (v : Fin n) :=
  ((List.finRange n).find? (joined G B 1 v)).getD v

theorem root_link (G : Net (Fin n) E) (B : Finset E) (v : Fin n) :
    Robust G B 1 v (root G B v) := by
  unfold root
  cases h : (List.finRange n).find? (joined G B 1 v) with
  | none => exact Robust.refl _ _ _ _
  | some a =>
    have hh := List.find?_some h
    exact (joined_spec _ _ _ _ _).mp hh

theorem root_eq {G : Net (Fin n) E} {B : Finset E} {u v : Fin n}
    (h : Robust G B 1 u v) : root G B u = root G B v := by
  have he : joined G B 1 u = joined G B 1 v := by
    funext a
    apply Bool.eq_iff_iff.mpr
    rw [joined_spec,joined_spec]
    exact ⟨h.symm.trans,h.trans⟩
  unfold root
  rw [he]
  cases hn : (List.finRange n).find? (joined G B 1 v) with
  | none =>
    exact False.elim (List.find?_eq_none.mp hn v (by simp)
      ((joined_spec _ _ _ _ _).mpr (Robust.refl G B 1 v)))
  | some a => rfl

theorem root_edge (G : Net (Fin n) E) (B : Finset E) :
    ∀ e ∈ B, root G B (G e).1 = root G B (G e).2 :=
  fun e he => root_eq ((robust_one G B e).mpr (mem_spans he))

abbrev Colors (E : Type*) (k : ℕ) := Fin k → Finset E

structure Connects [DecidableEq V] (G : Net V E) (D : Finset E) (A : Colors E k) : Prop where
  sub : ∀ i, A i ⊆ D
  disj : Pairwise (fun i j => Disjoint (A i) (A j))
  keep : ∀ a b, Robust G D (2*k) a b → ∀ i, Robust G (A i) 1 a b

variable [DecidableEq E] {G : Net (Fin n) E} {B D : Finset E} {A C : Colors E k}

def contract (G : Net (Fin n) E) (B : Finset E) := remap G (root G B)
def combine (A C : Colors E k) : Colors E k := fun i => A i ∪ C i

theorem combine_spec (hb : B ⊆ D) (hc : Common G B C)
    (ha : Connects (contract G B) (D \ B) A) : Connects G D (combine C A) := by
  have hd (i j : Fin k) : Disjoint (C i) (A j) :=
    disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (ha.sub j hj)).2 (hc.1 i hi)
  refine ⟨fun i => union_subset ((hc.1 i).trans hb)
    ((ha.sub i).trans sdiff_subset),?_,?_⟩
  · intro i j h
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hc.2.1 h,hd i j⟩,
      disjoint_union_right.mpr ⟨(hd j i).symm,ha.disj h⟩⟩
  · intro a b h i
    exact robust_lift (root_link G B) (fun e he => hc.2.2 e he i)
      (ha.keep _ _ (robust_remap (root_edge G B) h) i)

def EvenNet (G : Net (Fin n) E) (D : Finset E) :=
  ∀ S, Even (boundary G D S).card

theorem EvenNet.contract_even (h : EvenNet G D) (B : Finset E) :
    EvenNet (contract G B) (D \ B) := by
  intro S
  rw [contract,boundary_remap (root_edge G B)]
  exact h _

end LightEFTSpanners.Pack
