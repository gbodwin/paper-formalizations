import OnlineReachabilityPreservers.ZoneHaloTools

/-! An active three-step return puts an upper bound on the first score. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.SevenRanks
open Finset Detour
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows kept : Fin p → List (Fin n)}
  {P A B C D E R S : Fin p} {x y z u v w t : Fin n}

structure Core (rows kept : Fin p → List (Fin n)) : Prop extends Base rows where
  sub : ∀ i, (kept i).Sublist (rows i)
  arc : Saved rows kept (Arc rows)
  early : Saved rows kept (Early rows)

theorem Core.lift (h : Core rows kept) (step : Before kept P x y) :
    Before rows P x y := listBefore_of_sublist (h.simple P) (h.sub P) step

theorem Core.arcBound (h : Core rows kept)
    (start : x ∈ kept P) (on : y ∈ rows P)
    (first : Before kept A x u) (middle : Before kept B u v) (last : Before kept C v y)
    (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C) (pa : P ≠ A) (pb : P ≠ B) (pc : P ≠ C) :
    score rows (Arc rows) P x ≤ (rows P).idxOf y := by
  refine h.arc.bound (fun _ _ _ _ e => e.1) start on ?_
  rintro z b ⟨zx,R,S,t,rfl,pr,ps,rs,ext⟩ off yz
  have ha := apart off first.1
  have hb := apart off middle.1
  have hc := apart off last.1
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ha hb hc
  have f := h.lift first
  have m := h.lift middle
  have l := h.lift last
  have yx : Before rows P y x := ⟨on,zx.2.1,yz.2.2.trans zx.2.2⟩
  have uz : u ≠ z := fun e => h.notOn pa.symm f yx.2.1 (e.symm ▸ zx.1)
  have vz : v ≠ z := fun e => h.notOn pc.symm l (e.symm ▸ zx.1) on
  rcases ext with ⟨zt,xt,lt⟩ | ⟨tz,tx,lt⟩
  · have ut : u ≠ t := fun e => h.notOn ha.2 f xt.1 (e.symm ▸ xt.2.1)
    have vt : v ≠ t := by
      rintro rfl
      exact h.triangle yx xt l ps pc (Ne.symm hc.2)
    have yt : y ≠ t := fun e => h.notOn pr yz (e.symm ▸ zt.2.1) zt.1
    refine h.ban xt (.cons ⟨f,fun e => (ut e).elim⟩ (.cons ⟨m,fun e => (vt e).elim⟩
      (.cons ⟨l,fun e => (yt e).elim⟩ (.cons ⟨yz,fun e => (listBefore_ne zt e).elim⟩
      (.cons ⟨zt,fun _ => lt⟩ (.nil _)))))) ?_ ?_ (by simp)
    · simp [ab,ac,bc,pa.symm,pb.symm,pc.symm,ha.1,hb.1,hc.1,pr]
    simp [(Ne.symm ha.2),(Ne.symm hb.2),(Ne.symm hc.2),ps.symm,rs.symm]
  refine h.ban tz (.cons ⟨tx,fun e => (listBefore_ne zx e.symm).elim⟩
    (.cons ⟨f,fun e => (uz e).elim⟩ (.cons ⟨m,fun e => (vz e).elim⟩
    (.cons ⟨l,fun e => (listBefore_ne yz e).elim⟩
    (.cons ⟨yz,fun _ => lt⟩ (.nil _)))))) ?_ ?_ (by simp)
  · simp [ab,ac,bc,pa.symm,pb.symm,pc.symm,(Ne.symm ha.2),(Ne.symm hb.2),(Ne.symm hc.2),ps.symm]
  simp [rs,(Ne.symm ha.1),(Ne.symm hb.1),(Ne.symm hc.1),pr.symm]

end OnlineReachabilityPreservers.SevenRanks
