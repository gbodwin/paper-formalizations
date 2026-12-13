import OnlineReachabilityPreservers.ReturnStartsCount

/-! An upper bound on the total number of starts, in the original
system at the original cutoff. This includes overlapping returns. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.AllCrossings
open Finset Detour OrderedExpansion NarrowBudget
open HalfCrossing (Cross block)
local notation "Before" => SourceAudit.BeforeIn
variable {n p k W h : ℕ} {src kept : Fin p → List (Fin n)}
  {i j a c : Fin p} {x y z u v : Fin n}

def factor (h : ℕ) := 2 * (4*h)^2 * 72

theorem count (ss : ∀ i, (src i).Nodup) (free : HalfBridgeFree (Before src) (h+4))
    (pos : 0 < h) (hn : 0 < n) (hp : 0 < p)
    (slots : Fintype.card (ListBlockIndex src W) ≤ 3*p) :
    let B := ∑ i, (starts src W h i).length
    B ≤ factor h * max n p ∨ B^4 ≤ (factor h)^4 * (n^2*p^2*(eligible src W).card) := by
  intro B
  obtain ⟨kept,base,sub,paid,back⟩ := select ss free (by omega) pos W
  by_cases large : 72*max n p ≤ ∑ i, (kept i).length
  · have size := volume ss base sub back le_rfl hn hp slots large
    refine Or.inr ((Nat.pow_le_pow_left paid 4).trans ?_)
    rw [factor,mul_pow (2 * (4*h)^2) (∑ i, (kept i).length),mul_pow _ 72,mul_assoc]
    exact Nat.mul_le_mul_left _ size
  left
  exact paid.trans ((Nat.mul_le_mul_left _ (le_of_not_ge large)).trans_eq (mul_assoc ..).symm)

variable {V : Type} [LinearOrder V] [Fintype V] {rows : Fin p → List V}

/-- The vertex type may already consist of degree copies. The order
on the labels has no role in the local comparisons. -/
theorem encode (ss : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) k) (W h : ℕ) :
    ∃ src : Fin p → List (Fin (Fintype.card V)), (∀ i, (src i).Nodup) ∧
      HalfBridgeFree (Before src) k ∧ (∀ i, (src i).length = (rows i).length) ∧
      ∀ i, (starts rows W h i).length ≤ (starts src W h i).length := by
  let e := Fintype.equivFin V
  let out i := (rows i).map e
  have nd i : (out i).Nodup := (ss i).map e.injective
  have decode i : (out i).map e.symm = rows i := by simp [out,List.map_map]
  refine ⟨out,nd,?_,fun i => List.length_map e,?_⟩
  · intro d small b early
    let old : Bridge (Before rows) d :=
      b.mapVertices e.symm e.symm.injective (fun i _ _ step => by
        simpa only [SourceAudit.BeforeIn,decode] using
          listBefore_map e.symm ((decode i).symm ▸ ss i) step)
    exact free small old early
  have route {x y : V} {b} (r : Route rows x y b) : Route out (e x) (e y) b := by
    induction r with
    | nil => exact .nil _
    | @cons j _ _ _ _ step _ ih => exact .cons (listBefore_map e (nd j) step) ih
  intro i
  have index {x : V} (m : x ∈ rows i) : (out i).idxOf (e x) = (rows i).idxOf x := by
    have bound := List.idxOf_lt_length_of_mem m
    have mapped : (rows i).idxOf x < (out i).length := by simpa only [out,List.length_map] using bound
    have eq := (nd i).idxOf_getElem (i := (rows i).idxOf x) mapped
    dsimp [out] at eq ⊢
    rwa [List.getElem_map,List.getElem_idxOf bound] at eq
  have left : (starts rows W h i).Nodup := List.filter_sublist.nodup (ss i)
  have right : (starts out W h i).Nodup := List.filter_sublist.nodup (nd i)
  rw [← List.toFinset_card_of_nodup left,← List.toFinset_card_of_nodup right]
  refine card_le_card_of_injOn e ?_ e.injective.injOn
  intro x m
  obtain ⟨on,y,b,walk,simple,off,len,hit,lt⟩ := mem_starts.mp (List.mem_toFinset.mp m)
  refine List.mem_toFinset.mpr (mem_starts.mpr ⟨List.mem_map_of_mem on,_,_,route walk,simple,
    off,len,List.mem_map_of_mem hit,?_⟩)
  simpa only [block,index hit,index on] using lt

end OnlineReachabilityPreservers.AllCrossings
