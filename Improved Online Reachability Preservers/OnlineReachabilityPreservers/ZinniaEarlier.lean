import OnlineReachabilityPreservers.ZinniaJoin

/-! An earlier competing last row must be the closing row of the original triangle. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Zinnia
open Finset HalfCrossing Yew
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows : Fin p → List (Fin n)}

variable {t : Corner rows} {u v w : Fin n} {a b d : Fin p}

theorem earlier (s : Step t u) (m : Mixed t b v) (one : Unique rows)
    (free : HalfBridgeFree (Before rows) 6) (ad : a ≠ d) (yw : t.y ≠ w)
    (uw : Before rows a u w) (wv : Before rows d w v) (lt : d < b) : t.k = d := by
  by_contra kd
  rcases s.left with eq|xu
  · subst u
    exact from_start m one (five free) ad yw uw wv lt
  by_cases ia : t.i = a
  · subst a
    exact from_start m one (five free) ad yw (join xu uw) wv lt
  obtain ⟨xv,zv,kb⟩ := m.separate one
  have ju : t.j ≠ a := fun e => t.ij (same_row one s.right (e.symm ▸ uw.1) t.yz.1)
  have jd : t.j ≠ d := fun e => m.jb.symm (same_row one m.step t.yz.1 (e.symm ▸ wv.2.1))
  have ka : t.k ≠ a := fun e => t.ik (same_row one xu t.zx.2.1 (e.symm ▸ uw.1))
  have id' : t.i ≠ d := fun e => m.ib.symm (same_row one m.step t.xy.2.1 (e.symm ▸ wv.2.1))
  have ba : b ≠ a := fun e => m.ib (same_row one s.right (e.symm ▸ uw.1) m.step.1)
  have xw : t.x ≠ w := fun e => ia (same_row one xu (e.symm ▸ uw.2.1) uw.1)
  have zu : t.z ≠ u := fun e => t.ik (same_row one xu t.zx.2.1 (e ▸ t.zx.1))
  have uv : u ≠ v := fun e => m.ib (same_row one s.right (e.symm ▸ m.step.2.1) m.step.1)
  have zw : t.z ≠ w := by
    rintro rfl
    exact free (by decide) (threeListBridge jd m.jb.symm lt.ne.symm t.yz wv m.step) lt
  have xy := listBefore_ne t.xy
  have yz := listBefore_ne t.yz
  have zx := listBefore_ne t.zx
  have yv := listBefore_ne m.step
  have yu := (listBefore_ne s.right).symm
  have xu' := listBefore_ne xu
  have uw' := listBefore_ne uw
  have wv' := listBefore_ne wv
  have db := lt.ne
  have jk := t.jk
  have ji := t.ij.symm
  have ki := t.ik.symm
  have jb := m.jb
  have ib := m.ib
  let B : Bridge (Before rows) 4 :=
    ⟨![t.y,t.z,t.x,u,w,v],![t.j,t.k,t.i,a,d],b,by
      apply List.nodup_ofFn.mp
      change [t.y,t.z,t.x,u,w,v].Nodup
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or]
      grind,by
      apply List.nodup_ofFn.mp
      change [t.j,t.k,t.i,a,d].Nodup
      simp [jk,ji,ju,jd,ki,ka,kd,ia,id',ad],by
      intro l
      fin_cases l <;> simp <;> grind,m.step,by
      intro l
      fin_cases l
      · exact t.yz
      · exact t.zx
      · exact xu
      · exact uw
      · exact wv⟩
  exact free (by decide) B lt

end OnlineReachabilityPreservers.Zinnia
