import OnlineReachabilityPreservers.CragContacts

/-! Rigidity in the full family. All competing peaks use one final row.
Their greatest common successor is the given one. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Crag
open Finset Detour LastArc HalfCrossing NarrowBudget AllCrossings
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {src rows : Fin p → List (Fin n)}
  {i j a b c d e : Fin p} {x y z t v m : Fin n}
variable (one : Unique src) (free : HalfBridgeFree (Before src) 6)
    (P : Peak src x y z a j) (Q : Peak src x y t b c) (R : Back src x z a j v m d e)

include one free P Q R in
theorem middle_clear (diff : j ≠ c) : v ≠ t := by
  rintro rfl
  obtain ⟨_,ce⟩ := right_clear one free P Q R
  have ca := (cross_labels one P Q).1.symm
  have ea := R.ea
  have ej := R.ej
  let G (i : Fin p) (u : Fin n) := u = z → i < j
  have mz : Before src a m z := ⟨R.land.1,P.left.2.1,R.land.2.2.trans P.left.2.2⟩
  have route : Guarded src G y z [c,e,a] :=
    .cons ⟨Q.right,fun eq => (listBefore_ne R.first eq.symm).elim⟩
      (.cons ⟨R.next,fun eq => (listBefore_ne mz eq).elim⟩
        (.cons ⟨mz,fun _ => P.early⟩ (.nil _)))
  obtain ⟨_,le,w,h,f⟩ := route.bridge (by simp [ce,ca,ea])
    (by simp [diff,ej.symm,P.early.ne']) P.right (by simp : [c,e,a].length+1 ≤ 6)
  exact free le w (by rw [h]; exact f rfl)

include one free P Q R in
theorem pin : j = c := by
  by_contra diff
  have ab : a ≠ b := fun eq => diff (common_left one free P Q eq)
  have zt : z ≠ t := by
    rintro rfl
    exact listBefore_ne P.left (one ab P.left.1 Q.left.1 P.left.2.1 Q.left.2.1)
  obtain ⟨bd,be,tm⟩ := left_clear one P Q R
  obtain ⟨cd,ce⟩ := right_clear one free P Q R
  have vt := middle_clear one free P Q R diff
  let G (i : Fin p) (u : Fin n) := u = t → i < c
  have route : Guarded src G y t [j,d,e,a,b] :=
    .cons ⟨P.right,fun h => (zt h).elim⟩
      (.cons ⟨R.first,fun h => (vt h).elim⟩
        (.cons ⟨R.next,fun h => (tm h.symm).elim⟩
          (.cons ⟨R.land,fun h => (listBefore_ne Q.left h).elim⟩
            (.cons ⟨Q.left,fun _ => Q.early⟩ (.nil _)))))
  obtain ⟨_,le,w,h,f⟩ := route.bridge
    (by simp [R.dj.symm,R.ej.symm,P.early.ne',(cross_labels one P Q).2,R.de,R.da,R.ea,
      bd.symm,be.symm,ab])
    (by simp [Ne.symm diff,cd,ce,(cross_labels one P Q).1.symm,Q.early.ne'])
    Q.right (by simp : [j,d,e,a,b].length+1 ≤ 6)
  exact free le w (by rw [h]; exact f rfl)

include one free P Q in
theorem greatest (rev : Reversible src x z a j) :
    j = c ∧ (src j).idxOf t ≤ (src j).idxOf z := by
  obtain ⟨v,m,d,e,U⟩ := rev
  obtain rfl := pin one free P Q U
  refine ⟨rfl,le_of_not_gt fun lt => ?_⟩
  have zt : Before src j z t := ⟨P.right.2.1,Q.right.2.1,lt⟩
  have ab : a ≠ b := by
    rintro rfl
    exact listBefore_ne zt (one P.early.ne P.left.2.1 P.right.2.1 Q.left.2.1 Q.right.2.1)
  have vt : v ≠ t := by
    rintro rfl
    exact listBefore_ne zt (one U.dj U.first.1 zt.1 U.first.2.1 zt.2.1)
  obtain ⟨bd,be,tm⟩ := left_clear one P Q U
  let G (i : Fin p) (u : Fin n) := u = t → i < j
  have route : Guarded src G z t [d,e,a,b] :=
    .cons ⟨U.first,fun h => (vt h).elim⟩
      (.cons ⟨U.next,fun h => (tm h.symm).elim⟩
        (.cons ⟨U.land,fun h => (listBefore_ne Q.left h).elim⟩
          (.cons ⟨Q.left,fun _ => Q.early⟩ (.nil _))))
  obtain ⟨_,le,w,h,f⟩ := route.bridge
    (by simp [U.de,U.da,U.ea,bd.symm,be.symm,ab])
    (by simp [U.dj.symm,U.ej.symm,P.early.ne',Q.early.ne'])
    zt (by simp : [d,e,a,b].length+1 ≤ 6)
  exact free le w (by rw [h]; exact f rfl)

end OnlineReachabilityPreservers.Crag
