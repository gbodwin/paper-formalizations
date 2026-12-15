import OnlineReachabilityPreservers.ZoneBerylEntry

/-! Reading landings in order on the reserved row rules out collisions, even for long returns. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Beryl
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}
variable {a r : Fin p} {v : Fin n}

theorem Record.through (c : Core rows core h) (free : HalfBridgeFree (Before rows) (h+4))
    (u : Record rows core h i j r x y z) (q : Record rows core h a b r x w v)
    (jb : j ≠ b) (ne : z ≠ v) :
    ∃ t, Guarded rows (Safe b v) w z t ∧ t.Nodup ∧ t.length ≤ h+2 ∧ r ∉ t ∧ b ∉ t := by
  obtain ⟨l,route,nd,len,e⟩ := q.skip.2.2
  have low := e.mono q.later
  have ext : r ∉ l := by
    intro hit
    obtain ⟨u',m⟩ := route.active hit
    simp [q.reserved] at m
  have off : b ∉ l := fun m => (low _ m).false
  by_cases hit : j ∈ l
  · obtain ⟨t,path,one,hb,sub⟩ := to_tail c route nd low u.tail hit
    exact ⟨t,Interior.guard path (fun d m _ _ => hb d m),one,
      sub.length_le.trans (by omega),fun m => ext (sub.subset m),fun m => off (sub.subset m)⟩
  have yv : y ≠ v := fun eq => u.absent (eq.symm ▸ q.on)
  obtain ⟨t,path,one,sub⟩ := enter c u route nd len low yv
  have ir : i ≠ r := fun eq => u.absent (eq ▸ u.skip.2.1.2.1)
  have ib : i ≠ b := fun eq => q.out free (eq ▸ u.skip.2.1.1)
  have miss {d} (a : d ∉ l) (di : i ≠ d) : d ∉ t := fun m =>
    (show d ∉ l ++ [i] by simp [a,di.symm]) (sub.subset m)
  refine ⟨t ++ [j],path.append (.cons ⟨u.exit,fun eq => (ne eq).elim⟩ (.nil _)),
    List.nodup_append_comm.mpr (List.nodup_cons.mpr ⟨miss hit u.later.ne,one⟩),?_,
    by simp [miss ext ir,u.prev.ne],by simp [miss off ib,jb.symm]⟩
  have bound := sub.length_le
  simp only [List.length_append,List.length_singleton] at bound ⊢
  omega

theorem Record.strict (c : Core rows core h) (free : HalfBridgeFree (Before rows) (h+4))
    (u : Record rows core h i j r x y z) (q : Record rows core h a b r x w v)
    (jb : j ≠ b) (step : Before rows r z v) : False := by
  obtain ⟨t,path,one,len,ext,off⟩ := u.through c free q jb (listBefore_ne step)
  have clean : (t ++ [r]).Nodup := List.nodup_append_comm.mpr (List.nodup_cons.mpr ⟨ext,one⟩)
  have walk := path.append (.cons ⟨step,fun _ => q.prev⟩ (.nil _))
  obtain ⟨d,bound,B,river,last⟩ := walk.bridge clean (by simp [off,q.prev.ne.symm]) q.exit
    (k := h+4) (by simp; omega)
  exact free bound B (by rw [river];exact last rfl)

theorem Record.unique (c : Core rows core h) (free : HalfBridgeFree (Before rows) (h+4))
    (u : Record rows core h i j r x y z) (q : Record rows core h a b r x w v) :
    i = a ∧ y = w ∧ j = b ∧ z = v := by
  by_cases jb : j = b
  · subst b
    obtain ⟨left,mid,right⟩ := u.same c free q
    exact ⟨left,mid,rfl,right⟩
  by_cases ne : z = v
  · subst v
    have small : HalfBridgeFree (Before rows) (h+3) := fun _ k => free (by omega)
    exact (jb (u.toCharge.unique c small q.toCharge).2.2).elim
  rcases listBefore_total (paths := rows) (i := r) u.on q.on ne with zv|vz
  · exact (u.strict c free q jb zv).elim
  exact (q.strict c free u (Ne.symm jb) vz).elim

end OnlineReachabilityPreservers.Detour.Beryl
