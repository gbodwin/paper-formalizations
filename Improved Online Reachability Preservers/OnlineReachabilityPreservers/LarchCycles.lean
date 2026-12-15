import OnlineReachabilityPreservers.LarchTrace

/-! Use one hyperedge per distinct support, without counting repeated rotations. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Larch
open Finset Detour
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [DecidableEq I] [DecidableEq V] {rows : I → List V}
variable [Fintype I] [Fintype V] {h r : ℕ} {s : Finset (I × V)}

noncomputable def cycles (rows : I → List V) (h : ℕ) : Finset (Finset (I × V)) := by
  classical
  exact (pieceIncidences rows univ).powerset.filter fun e =>
    ∃ i x y a s, Before rows i x y ∧ Trace rows y x a s ∧ a.Nodup ∧ i ∉ a ∧
      a.length ≤ h ∧ e = insert (i,x) (insert (i,y) s)

theorem inside (m : s ∈ cycles rows h) : s ⊆ pieceIncidences rows univ := by
  classical
  exact mem_powerset.mp (mem_filter.mp m).1

theorem lengths (m : s ∈ cycles rows h) (clear : NoCycle rows r) :
    2*r + 4 ≤ s.card ∧ s.card ≤ 2*(h+1) := by
  classical
  obtain ⟨_,i,x,y,a,t,step,b,nd,off,len,rfl⟩ := mem_filter.mp m
  have low : r < a.length := lt_of_not_ge fun l => clear step b.route nd off l
  rw [(Trace.cons step b).size (List.nodup_cons.mpr ⟨off,nd⟩),List.length_cons]
  omega

omit [DecidableEq I] [Fintype I] [Fintype V] in
theorem trivial_clear (rows : I → List V) : NoCycle rows 0 := by
  intro i x y a step back _ _ short
  have emp : a = [] := List.length_eq_zero_iff.mp (by omega)
  subst a
  cases back
  exact listBefore_ne step rfl

theorem avoid_cycles {kept : I → List V} (ss : ∀ i, (rows i).Nodup)
    (sub : ∀ i, (kept i).Sublist (rows i))
    (empty : ∀ s ∈ cycles rows h, ¬ s ⊆ pieceIncidences kept univ) : NoCycle kept h := by
  classical
  intro i x y a step back nd off len
  obtain ⟨s,t⟩ := record back
  have all := Trace.cons step t
  have yes : insert (i,x) (insert (i,y) s) ∈ cycles rows h := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr ?_,i,x,y,a,s,listBefore_of_sublist (ss i) (sub i) step,
      t.lift ss sub,nd,off,len,rfl⟩
    intro e he
    exact mem_pieceIncidences.mpr ⟨mem_univ _,((all.lift ss sub).label he).2⟩
  exact empty _ yes (fun e he => mem_pieceIncidences.mpr ⟨mem_univ _,(all.label he).2⟩)

end OnlineReachabilityPreservers.Larch
