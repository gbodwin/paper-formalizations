import OnlineReachabilityPreservers.RungsBound

/-! Four local comparisons at a position on a repaired row. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Willow
open Finset Comparison HalfCrossing Crest
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {src rows : Family n p} {i : Fin p} {x y z : Fin n}

/-- The two external steps use paths other than the home path. -/
def Via (rows : Family n p) (i : Fin p) (x z : Fin n) :=
  ∃ a b t, i ≠ a ∧ i ≠ b ∧ Before rows a x t ∧ Before rows b t z

def Link (rows : Family n p) (i : Fin p) (z x : Fin n) (out : Bool) :=
  x ∈ rows i ∧ if out then Via rows i z x else Via rows i x z

def Start (rows : Family n p) (i : Fin p) (z x : Fin n) (out : Bool) :=
  if out then RowArcStart rows i z x else RowEarlyStart rows i z x

def Sound (rows : Family n p) :=
  (∀ i, (rows i).Nodup) ∧ HalfBridgeFree (Before rows) 6 ∧ Unique rows ∧
  ∀ P z B, ¬ SharedDeparture rows P z B

theorem Sound.restrict (s : Sound src) (sub : ∀ i, (rows i).Sublist (src i)) :
    Sound rows := by
  have step {j u v} (h : Before rows j u v) : Before src j u v :=
    listBefore_of_sublist (s.1 _) (sub j) h
  refine ⟨fun i => (sub i).nodup (s.1 i),
    localOrderAdmissible_of_sublist (half := true) s.1 sub s.2.1,
    fun {i j _ _} ne a b c d => s.2.2.1 ne ((sub i).subset a) ((sub j).subset b)
      ((sub i).subset c) ((sub j).subset d),?_⟩
  rintro P z B ⟨C,R,x,y,u,t,pb,pc,pr,a,b,c,d,e,f,lt⟩
  exact s.2.2.2 P z B ⟨C,R,x,y,u,t,pb,pc,pr,step a,step b,step c,step d,step e,step f,lt⟩

theorem Start.on {b} (a : Start rows i z y b) : y ∈ rows i := by
  cases b <;> exact a.1.1

theorem early_out (a : Start rows i z y false) : Link rows i z y true := by
  obtain ⟨h,B,C,u,pb,pc,e,f,_⟩ := a
  exact ⟨h.1, B,C,u,pb,pc,e,f⟩

theorem ordered (s : Sound rows) {b} (a : Start rows i z y b) (l : Link rows i z x b) :
    (rows i).idxOf y ≤ (rows i).idxOf x := by
  have five : HalfBridgeFree (Before rows) 5 := fun _ h => s.2.1 (by omega)
  rcases l with ⟨on,r⟩
  cases b
  · obtain ⟨R,S,t,pr,ps,e,f⟩ := r
    exact (le_rowStartRank _ a.on (show RowEarlyStart rows i z y from a)).trans
      (rowEarlyStart_bound five (fun {_ _ _ _} ne => s.2.2.1 ne) on pr ps e f)
  obtain ⟨R,S,t,pr,ps,e,f⟩ := r
  exact (le_rowStartRank _ a.on (show RowArcStart rows i z y from a)).trans
    (rowArcStart_bound five (fun {_ _ _ _} ne => s.2.2.1 ne) s.2.2.2 on pr ps e f)

theorem lift_le (nd : (src i).Nodup) (sub : (rows i).Sublist (src i))
    (on : y ∈ rows i) (hit : x ∈ rows i) (le : (rows i).idxOf y ≤ (rows i).idxOf x) :
    block src W i y ≤ block src W i x := by
  by_cases eq : y = x
  · exact eq ▸ le_rfl
  rcases listBefore_total (paths := rows) (i := i) on hit eq with h|h
  · exact Nat.div_le_div_right (listBefore_of_sublist nd sub h).2.2.le
  exact (le.not_gt h.2.2).elim

end OnlineReachabilityPreservers.Willow
