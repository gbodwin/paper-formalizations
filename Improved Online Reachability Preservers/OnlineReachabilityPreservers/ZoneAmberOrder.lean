import OnlineReachabilityPreservers.ZoneAmberTriangle

/-! At a fixed incoming and outgoing row, two different triangles in the residual family must run in opposite orders. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Amber
open Finset HalfCrossing Yew Zinnia
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows : Fin p → List (Fin n)}
variable {t r : Corner rows}

theorem common (one : Unique rows) (i : t.i = r.i) (j : t.j = r.j) : t.y = r.y :=
  one t.ij t.xy.2.1 t.yz.1 (i ▸ r.xy.2.1) (j ▸ r.yz.1)

theorem reverse (ht : Complete t) (hr : Complete r) (one : Unique rows)
    (i : t.i = r.i) (j : t.j = r.j) (lt : Before rows t.i t.x r.x) :
    Before rows t.j r.z t.z := by
  have y := common one i j
  have ne : t.z ≠ r.z := by
    intro eq
    have h := edge ht.rotate hr.rotate one y eq
    exact listBefore_ne lt (congrArg Corner.z h)
  rcases listBefore_total (paths := rows) (i := t.j) t.yz.2.1 (j ▸ r.yz.2.1) ne with zz|zz
  · have h : First rows t.k t.i t.z t.x r.x :=
      ht.2.2 _ _ ⟨Or.inl rfl,t.zx⟩ lt
    have l : Before rows r.j t.z r.z := j ▸ zz
    have g : First rows r.j r.k t.z r.z r.x :=
      hr.2.1 _ _ ⟨Or.inr (show Before rows r.j r.y t.z by rw [← j,← y]; exact t.yz),l⟩ r.zx
    have clash := (h.unique g t.zx lt l r.zx).1
    exact (t.jk (j.trans clash.symm)).elim
  exact zz

theorem across (ht : Complete t) (hr : Complete r) (one : Unique rows)
    (free : HalfBridgeFree (Before rows) 6) (i : t.i = r.i) (j : t.j = r.j)
    (lt : Before rows t.i t.x r.x) : r.k < t.i := by
  have zz := reverse ht hr one i j lt
  have ki : t.k ≠ r.k := fun e => listBefore_ne lt
    (one t.ik lt.1 t.zx.2.1 lt.2.1 (e ▸ r.zx.2.1))
  have jk : t.j ≠ r.k := j ▸ r.jk
  have ik : t.i ≠ r.k := i ▸ r.ik
  have cross : r.z ≠ t.x := fun e => t.ij
    (same_row one t.xy (e ▸ zz.1) t.yz.1)
  have cross' : t.z ≠ r.x := fun e => t.ik
    (same_row one lt t.zx.2.1 (e ▸ t.zx.1))
  have zx := listBefore_ne t.zx
  have xx := listBefore_ne lt
  have z'x' := listBefore_ne r.zx
  have z'z := listBefore_ne zz
  have ji := t.ij.symm
  have jk' := t.jk
  have ki' := t.ik.symm
  let B : Bridge (Before rows) 2 :=
    ⟨![r.z,t.z,t.x,r.x],![t.j,t.k,t.i],r.k,by
      apply List.nodup_ofFn.mp
      change [r.z,t.z,t.x,r.x].Nodup
      simp [z'z,cross,z'x',zx,cross',xx],by
      apply List.nodup_ofFn.mp
      change [t.j,t.k,t.i].Nodup
      simp [jk',ji,ki'],by
      intro a
      fin_cases a <;> simp <;> grind,r.zx,by
      intro a
      fin_cases a
      · exact zz
      · exact t.zx
      · exact lt⟩
  exact lt_of_le_of_ne (le_of_not_gt fun e => free (by decide) B e) ik.symm

end OnlineReachabilityPreservers.Amber
