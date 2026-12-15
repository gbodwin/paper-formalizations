import OnlineReachabilityPreservers.ZinniaInterval

/-! When a competing path uses the closing row, join the consecutive steps on that row. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Zinnia
open Finset HalfCrossing Yew
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows : Fin p → List (Fin n)}

variable {t : Corner rows} {v w : Fin n} {a b d : Fin p}

theorem join {x y z : Fin n} (h : Before rows a x y) (g : Before rows a y z) :
    Before rows a x z := ⟨h.1,g.2.1,lt_trans h.2.2 g.2.2⟩

theorem from_start (m : Mixed t b v) (one : Unique rows)
    (free : HalfBridgeFree (Before rows) 5) (ad : a ≠ d) (yw : t.y ≠ w)
    (xw : Before rows a t.x w) (wv : Before rows d w v) (lt : d < b) : False := by
  by_cases ka : t.k = a
  · subst a
    obtain ⟨_,zv,kb⟩ := m.separate one
    have zw := join t.zx xw
    have jd : t.j ≠ d := fun e => m.jb.symm (same_row one m.step t.yz.1 (e.symm ▸ wv.2.1))
    have yz := listBefore_ne t.yz
    have yv := listBefore_ne m.step
    have zw' := listBefore_ne zw
    have wv' := listBefore_ne wv
    have jk := t.jk
    have jb := m.jb
    have db := lt.ne
    let B : Bridge (Before rows) 2 :=
      ⟨![t.y,t.z,w,v],![t.j,t.k,d],b,by
        apply List.nodup_ofFn.mp
        change [t.y,t.z,w,v].Nodup
        simp [yz,yw,yv,zw',zv,wv'],by
        apply List.nodup_ofFn.mp
        change [t.j,t.k,d].Nodup
        simp [jk,jd,ad],by
        intro l
        fin_cases l <;> simp <;> grind,m.step,by
        intro l
        fin_cases l
        · exact t.yz
        · exact zw
        · exact wv⟩
    exact free (by decide) B lt
  exact m.bypass one free ka ad yw xw wv lt

end OnlineReachabilityPreservers.Zinnia
