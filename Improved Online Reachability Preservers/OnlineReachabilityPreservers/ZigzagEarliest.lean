import OnlineReachabilityPreservers.ZigzagCost

/-! Choose the least arrival label on every short cycle. The return then
uses only later paths, while both continuation labels are earlier. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.DescendingReturn
open Finset Detour
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p h : ℕ} {rows : Fin p → List (Fin n)}

noncomputable def rising (rows : Fin p → List (Fin n)) (h : ℕ) :=
  (univ : Finset (Fin p × Fin n × Fin n)).filter fun t =>
    Before rows t.1 t.2.1 t.2.2 ∧ ∃ l, Route rows t.2.2 t.2.1 l ∧ l.Nodup ∧
      (∀ j ∈ l, t.1 < j) ∧ l.length ≤ h

private theorem supported {x y : Fin n} {l : List (Fin p)} {A E}
    (ss : ∀ i, (rows i).Nodup) (tr : Interior.Trace rows x y l A)
    (away : Disjoint A E) : Route (erasePieceIncidences rows E) x y l := by
  induction tr with
  | nil => exact .nil _
  | @cons i x y z a A step tail ih =>
    rw [disjoint_insert_left,disjoint_insert_left] at away
    have left := mem_erasePieceIncidences.mpr ⟨step.1,away.1⟩
    have right := mem_erasePieceIncidences.mpr ⟨step.2.1,away.2.1⟩
    exact .cons ((listBefore_sublist_iff (ss i) (erasePieceIncidences_sublist rows E i)
      left right).mpr step) (ih away.2.2)

theorem first_label {x : Fin n} {l : List (Fin p)}
    {kept : Fin p → List (Fin n)}
    (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (kept i).Sublist (rows i))
    (r : Route kept x x l) (nd : l.Nodup) (ne : l ≠ []) (small : l.length ≤ h+1) :
    ∃ i u v, (i,u,v) ∈ rising rows h ∧ v ∈ kept i := by
  obtain ⟨i,u,v,b,step,back,len,clean,_,after⟩ :=
    Detour.latest (I := OrderDual (Fin p)) r nd ne
  exact ⟨i,u,v,mem_filter.mpr ⟨mem_univ _,listBefore_of_sublist (ss i) (sub i) step,
    b,back.lift ss sub,clean,after,Nat.le_of_succ_le_succ (len.trans_le small)⟩,step.2.1⟩

/-- No exceptional incidences or prior cycle certificate are required. -/
theorem first_cover (ss : ∀ i, (rows i).Nodup) (h : ℕ) :
    Cover rows h 1 (rising rows h) ∅ := by
  constructor
  · rintro ⟨i,x,y⟩ m
    obtain ⟨step,l,path,nd,after,small⟩ := (mem_filter.mp m).2
    exact mem_filter.mpr ⟨mem_univ _,step.2.1,step,l,path,nd,
      fun mem => lt_irrefl i (after i mem),small⟩
  intro x l A tr nd ne len
  by_contra bad
  let E := ∅ ∪ heavy (rising rows h) 1
  have away : Disjoint A E := disjoint_left.mpr fun q h g => bad ⟨q,mem_inter.mpr ⟨h,g⟩⟩
  obtain ⟨i,u,v,mark,on⟩ := first_label ss (erasePieceIncidences_sublist rows E)
    (supported ss tr away) nd ne len
  exact (mem_erasePieceIncidences.mp on).2 (mem_union_right _ (mem_filter.mpr
    ⟨mem_univ _,card_pos.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,mark⟩⟩⟩))

end OnlineReachabilityPreservers.DescendingReturn
