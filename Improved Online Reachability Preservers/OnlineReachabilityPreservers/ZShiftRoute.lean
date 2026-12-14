import OnlineReachabilityPreservers.ZShiftProject

/-! A return crossing the new cut from a protected position also
crosses an old cut after projection. No order on the copies of a
given vertex is required. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.ShiftWidth
open Finset Detour Comparison
local notation "Before" => SourceAudit.BeforeIn
variable {V : Type} [LinearOrder V] {n p W h : ℕ} {rows : Family n p}
  {out : Fin p → List V} {f : V → Fin n} {T : Fin p → Finset (Fin n)}
  {i : Fin p} {x y : V} {a : List (Fin p)}

theorem project_gap (ss : ∀ i, (rows i).Nodup)
    (sub : ∀ i, ((out i).map f).Sublist (rows i)) (left : x ∈ out i) (right : y ∈ out i)
    (lt : (out i).idxOf x + h < (out i).idxOf y) :
    (rows i).idxOf (f x) + h < (rows i).idxOf (f y) := by
  have nd := (sub i).nodup (ss i)
  apply gap_sublist (sub i) (ss i) (List.mem_map_of_mem left) (List.mem_map_of_mem right)
  rwa [projected_index nd left,projected_index nd right]

theorem project_route (ss : ∀ i, (rows i).Nodup)
    (sub : ∀ i, ((out i).map f).Sublist (rows i))
    (r : Route out x y a) : Route rows (f x) (f y) a := by
  induction r with
  | nil => exact .nil _
  | @cons i x z y a step _ ih =>
    exact .cons (i := i) ⟨(sub i).subset (List.mem_map_of_mem step.1),
      (sub i).subset (List.mem_map_of_mem step.2.1),
      project_gap (h := 0) ss sub step.1 step.2.1 step.2.2⟩ ih

theorem quiet (ss : ∀ i, (rows i).Nodup)
    (sub : ∀ i, ((out i).map f).Sublist (rows i))
    (inside : ∀ i v, v ∈ out i → f v ∈ T i)
    (pos : 0 < W) (safe : FixedReturn.Quiet rows (W/2+1) h T)
    (mark : x ∈ protect W (out i)) : ¬ HalfCrossing.Cross out W i x h := by
  classical
  rintro ⟨z,u,route,simple,off,len,on,lt⟩
  obtain ⟨mx,ok⟩ := mem_filter.mp mark
  have here := List.mem_toFinset.mp mx
  refine safe i (f x) (inside i x here) ⟨f z,u,project_route ss sub route,simple,off,len,
    (sub i).subset (List.mem_map_of_mem on),?_,?_⟩
  · have far := project_gap ss sub on here (gap pos ok lt)
    unfold OnlineReachabilityPreservers.Span.block
    have add := Nat.add_div_right ((rows i).idxOf (f z)) (Nat.succ_pos (W/2))
    have le := Nat.div_le_div_right (show (rows i).idxOf (f z) + (W/2+1) ≤
      (rows i).idxOf (f x) by omega) (c := W/2+1)
    exact add.symm.trans_le le
  intro j m
  obtain ⟨v,hv⟩ := route.active m
  exact ⟨f v,inside j v hv⟩

end OnlineReachabilityPreservers.ShiftWidth
