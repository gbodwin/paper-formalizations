import LightEFTSpanners.CorrectedStoredRefinement

/-! The reference search returns actual sublists, bounding later
host-table allocations independently of search time. -/
namespace LightEFTSpanners.Raw.Reference
open Hosts
variable {n : ℕ}

theorem vectors_only {α : Type*} (xs : List α) (p : ℕ) (a : Fin p → α)
    (h : a ∈ vectors xs p) : ∀ i, a i ∈ xs := by
  induction p with
  | zero => intro i; exact Fin.elim0 i
  | succ p ih =>
    change a ∈ xs.flatMap (fun x =>
      (vectors xs p).map (Fin.cons (α:=fun _ : Fin (p+1) => α) x)) at h
    obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using hx
    · simpa only [Fin.cons_succ] using ih _ hy j

theorem pack_sublist (xs : List (Row n)) (Z : Finset (Key n)) (q : ℕ)
    (i : Fin (q+1)) : (pack xs Z q i).Sublist (pairs xs) := by
  unfold pack
  cases h : (packOptions xs q).find? (packingTest xs Z) with
  | none => exact List.nil_sublist _
  | some a =>
    exact List.mem_sublists.mp (vectors_only _ (q+1) a (List.mem_of_find?_eq_some h) i)

theorem pack_length (xs : List (Row n)) (Z : Finset (Key n)) (q : ℕ)
    (i : Fin (q+1)) : (pack xs Z q i).length ≤ xs.length := by
  simpa only [pairs,List.length_map] using (pack_sublist xs Z q i).length_le

end LightEFTSpanners.Raw.Reference
