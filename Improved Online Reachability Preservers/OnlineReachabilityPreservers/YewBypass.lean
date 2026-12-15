import OnlineReachabilityPreservers.YewMixed

/-! A competing mixed route ending on an earlier row would give a forbidden half bridge of size five. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Yew
open Finset HalfCrossing
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows : Fin p → List (Fin n)}

theorem Mixed.bypass {t : Corner rows} {b a d : Fin p} {v w : Fin n}
    (m : Mixed t b v) (one : Unique rows) (free : HalfBridgeFree (Before rows) 5)
    (ka : t.k ≠ a) (ad : a ≠ d) (yw : t.y ≠ w)
    (xw : Before rows a t.x w) (wv : Before rows d w v) (lt : d < b) : False := by
  obtain ⟨xv,zv,kb⟩ := m.separate one
  have ja : t.j ≠ a := fun e => t.ij (same_row one t.xy (e.symm ▸ xw.1) t.yz.1)
  have jd : t.j ≠ d := fun e => m.jb.symm (same_row one m.step t.yz.1 (e.symm ▸ wv.2.1))
  have kd : t.k ≠ d := fun e => ka.symm (same_row one xw t.zx.2.1 (e.symm ▸ wv.1))
  have zw : t.z ≠ w := fun e => ka (same_row one t.zx (e.symm ▸ xw.2.1) xw.1)
  have ba : b ≠ a := fun e => m.ib (same_row one t.xy (e.symm ▸ xw.1) m.step.1)
  have jk := t.jk
  have jb := m.jb
  have xy := listBefore_ne t.xy
  have yz := listBefore_ne t.yz
  have zx := listBefore_ne t.zx
  have yv := listBefore_ne m.step
  have xw' := listBefore_ne xw
  have wv' := listBefore_ne wv
  have db := lt.ne
  let B : Bridge (Before rows) 3 :=
    ⟨![t.y,t.z,t.x,w,v],![t.j,t.k,a,d],b,by
      apply List.nodup_ofFn.mp
      change [t.y,t.z,t.x,w,v].Nodup
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or]
      grind,by
      apply List.nodup_ofFn.mp
      change [t.j,t.k,a,d].Nodup
      simp [jk,ja,jd,ka,kd,ad],by
      intro l
      fin_cases l <;> simp <;> grind,m.step,by
      intro l
      fin_cases l
      · exact t.yz
      · exact t.zx
      · exact xw
      · exact wv⟩
  exact free (by decide) B lt

end OnlineReachabilityPreservers.Yew
