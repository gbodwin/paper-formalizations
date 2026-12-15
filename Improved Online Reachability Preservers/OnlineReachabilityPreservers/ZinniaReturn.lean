import OnlineReachabilityPreservers.ZinniaVisits

/-! Apply the earlier-path constraint twice. The second forced ordering gives a three-step route competing against the late path. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Zinnia
open Finset HalfCrossing Yew
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows : Fin p → List (Fin n)}

variable {t r : Corner rows} {u v : Fin n} {b d : Fin p}

theorem reverse_order (s : Step t u) (m : Mixed t b v)
    (q : Step r u) (f : Mixed r d v) (one : Unique rows)
    (free : HalfBridgeFree (Before rows) 6) (lt : d < b) :
    t.k = d ∧ r.k = t.j ∧ Before rows t.j t.y r.x := by
  have yw : t.y ≠ r.y := fun e =>
    lt.ne (same_row one f.step (e ▸ m.step.1) m.step.2.1)
  obtain ⟨kd,jk,vz,_⟩ := forced s m one free f.ib yw q.right f.step lt
  subst d
  have wz : Mixed r t.k t.z := ⟨f.ib,f.jb,join f.step vz⟩
  obtain ⟨kj,_,zs,_⟩ := forced q wz one free t.ij yw.symm s.right t.yz jk
  have za : Before rows t.j t.z r.x := kj ▸ join zs r.zx
  exact ⟨rfl,kj,join t.yz za⟩

theorem no_earlier (s : Step t u) (m : Mixed t b v)
    (q : Step r u) (f : Mixed r d v) (one : Unique rows)
    (free : HalfBridgeFree (Before rows) 6) (lt : d < b) : False := by
  obtain ⟨kd,kj,ya⟩ := reverse_order s m q f one free lt
  subst d
  have yw : t.y ≠ r.y := fun e =>
    lt.ne (same_row one f.step (e ▸ m.step.1) m.step.2.1)
  have rb : r.i ≠ b := fun e => m.ib (same_row one s.right (e ▸ q.right.1) m.step.1)
  have av : r.x ≠ v := fun e => f.ib.symm (same_row one f.step r.xy.2.1 (e ▸ r.xy.1))
  have jr : t.j ≠ r.i := kj ▸ r.ik.symm
  have jk := t.jk
  have rk := f.ib
  have jb := m.jb
  have kb := lt.ne
  have ya' := listBefore_ne ya
  have yv := listBefore_ne m.step
  have aw := listBefore_ne r.xy
  have wv := listBefore_ne f.step
  let B : Bridge (Before rows) 2 :=
    ⟨![t.y,r.x,r.y,v],![t.j,r.i,t.k],b,by
      apply List.nodup_ofFn.mp
      change [t.y,r.x,r.y,v].Nodup
      simp [ya',yw,yv,aw,av,wv],by
      apply List.nodup_ofFn.mp
      change [t.j,r.i,t.k].Nodup
      simp [jr,jk,rk],by
      intro l
      fin_cases l <;> simp <;> grind,m.step,by
      intro l
      fin_cases l
      · exact ya
      · exact r.xy
      · exact f.step⟩
  exact free (by decide) B lt

end OnlineReachabilityPreservers.Zinnia
