import OnlineReachabilityPreservers.YewCorner

/-! Switch from one triangle to another at a common middle. The unused two edges give a reverse route. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Yew
open Finset HalfCrossing
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows : Fin p → List (Fin n)}

structure Mixed (t : Corner rows) (b : Fin p) (v : Fin n) : Prop where
  ib : t.i ≠ b
  jb : t.j ≠ b
  step : Before rows b t.y v

variable {t : Corner rows} {b : Fin p} {v : Fin n}

theorem Packed.mix {L : Type} {f : L → Corner rows} (h : Packed f)
    {a c : L} (ne : a ≠ c) (atY : (f a).y = (f c).y) :
    Mixed (f a) (f c).j (f c).z := by
  have off : ((f c).j,(f c).y) ∉ marks (f a) :=
    fun m => ne (h.eq m (by simp [marks]))
  refine ⟨fun eq => off ?_,fun eq => off ?_,by rw [atY]; exact (f c).yz⟩
  · rw [← atY,← eq]; simp [marks]
  · rw [← atY,← eq]; simp [marks]

theorem Mixed.separate (m : Mixed t b v) (one : Unique rows) :
    t.x ≠ v ∧ t.z ≠ v ∧ t.k ≠ b := by
  refine ⟨fun e => m.ib (same_row one t.xy (e.symm ▸ m.step.2.1) m.step.1),
    fun e => m.jb (same_row one t.yz m.step.1 (e.symm ▸ m.step.2.1)),fun e => ?_⟩
  exact t.ik (same_row one t.xy t.zx.2.1 (e.symm ▸ m.step.1))

theorem Mixed.no_forward (m : Mixed t b v) (one : Unique rows)
    (free : HalfBridgeFree (Before rows) 5) {r : Fin p} (direct : Before rows r t.x v) : False := by
  obtain ⟨xv,zv,kb⟩ := m.separate one
  have ri : r ≠ t.i := fun e => m.ib.symm (same_row one m.step t.xy.2.1 (e ▸ direct.2.1))
  have rb : r ≠ b := fun e => m.ib (same_row one t.xy (e ▸ direct.1) m.step.1)
  have jr : t.j ≠ r := fun e => t.ij (same_row one t.xy (e.symm ▸ direct.1) t.yz.1)
  have lt : r < b := lt_of_le_of_ne (le_of_not_gt fun l =>
    free (by decide) (threeListBridge m.ib ri rb t.xy m.step direct) l) rb
  by_cases kr : t.k = r
  · subst r
    have zv' : Before rows t.k t.z v := ⟨t.zx.1,direct.2.1,lt_trans t.zx.2.2 direct.2.2⟩
    exact free (by decide) (threeListBridge t.jk m.jb.symm kb.symm t.yz zv' m.step) lt
  have xy := listBefore_ne t.xy
  have yz := listBefore_ne t.yz
  have zx := listBefore_ne t.zx
  have yv := listBefore_ne m.step
  have jk := t.jk
  have jb := m.jb
  let B : Bridge (Before rows) 2 :=
    ⟨![t.y,t.z,t.x,v],![t.j,t.k,r],b,by
      apply List.nodup_ofFn.mp
      change [t.y,t.z,t.x,v].Nodup
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or]
      grind,by
      apply List.nodup_ofFn.mp
      change [t.j,t.k,r].Nodup
      simp [jk,jr,kr],by
      intro l
      fin_cases l <;> simp <;> grind,m.step,by
      intro l
      fin_cases l
      · exact t.yz
      · exact t.zx
      · exact direct⟩
  exact free (by decide) B lt

end OnlineReachabilityPreservers.Yew
