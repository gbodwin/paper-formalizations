import OnlineReachabilityPreservers.VertexMask

/-! Retain the original copy ranks when positions have been removed.
The screening test concerns returns in the original system. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.VertexTrace
open Detour DescendingReturn Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h : ℕ} {rows kept : Fin p → List (Fin n)} {S : Finset (Fin n)}

theorem repair (ss : ∀ i, (rows i).Nodup)
    (ok : HalfBridgeFree (Before rows) (h+4))
    (sub : ∀ i, (kept i).Sublist (rows i))
    (quiet : Quiet rows kept h S)
    (avoid : ∀ i x, x ∈ kept i → (i,x) ∉ mask rows (4*(∑ i, (rows i).length)/n) S)
    (mass : 9*(∑ i, (rows i).length) ≤ 10*∑ i, (kept i).length) :
    Splice.Repairable rows h := by
  let w := 4*(∑ i, (rows i).length)/n
  let raw := splitListVertices rows w
  let f : ListVertexBlockIndex rows w → Fin n := fun x => x.fst
  have pull (i) : ∃ l : List (ListVertexBlockIndex rows w), l.Sublist (raw i) ∧ kept i = l.map f := by
    apply List.sublist_map_iff.mp
    simpa only [raw,f,splitListVertices_project] using sub i
  choose copies inside eq using pull
  have on ⦃i x y⦄ (step : Before copies i x y) :
      Before rows i (f x) (f y) ∧ f y ∈ kept i := by
    constructor
    · exact splitListVertices_step (width := w) (ss i)
        (listBefore_of_sublist (paths := raw) (splitListVertices_simple rows w i (ss i))
          (inside i) step)
    rw [eq]
    exact List.mem_map_of_mem step.2.1
  have zero {i} {x : ListVertexBlockIndex rows w} (m : x ∈ copies i) (out : f x ∉ S) :
      x.snd.val = 0 := by
    apply block_zero ((inside i).subset m) _ out
    apply avoid
    rw [eq]
    exact List.mem_map_of_mem m
  have safe : Safe copies f (h+1) := by
    apply quiet.safe f on
    intro i j x y mx my same diff
    by_contra out
    have a := zero mx out
    have b := zero my (same ▸ out)
    rcases x with ⟨v,u⟩
    rcases y with ⟨z,t⟩
    change v = z at same
    subst z
    have e : u = t := Fin.ext (a.trans b.symm)
    exact diff (by rw [e])
  have len (i) : (copies i).length = (kept i).length := by rw [eq,List.length_map]
  exact ⟨copies,inside,project_safe ok f (fun {_ _ _} s => (on s).1)
    (by rw [show h+4-3 = h+1 by omega]; exact safe),by simpa only [len] using mass⟩

end OnlineReachabilityPreservers.VertexTrace
