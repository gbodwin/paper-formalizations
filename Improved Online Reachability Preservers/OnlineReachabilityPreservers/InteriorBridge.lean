import OnlineReachabilityPreservers.InteriorEntry

/-! If two records have the same start and the same external row, order
their landings on that row. A tie is broken by the second labels. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Interior
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [LinearOrder I] [DecidableEq V] {rows : I → List V}
  {i j a b c : I} {x y w z v : V} {l s : List I} {h : ℕ}

private theorem enter (p : Entry rows h i j c x y z l)
    (q : Entry rows h a b c x w v s) (free : HalfBridgeFree (Before rows) 6)
    (mi : i ∉ s.tail.dropLast) (mj : j ∉ s.dropLast) :
    ∃ t, Guarded rows (fun r u => u = v → r < b) w y t ∧ t.Nodup ∧
      t.Sublist (s ++ [i]) ∧ j ∉ t := by
  have yv : y ≠ v := fun eq => p.absent (eq.symm ▸ q.on)
  rcases end_cases s mi with miss|⟨t,rfl⟩
  · have back : Guarded rows (fun r u => u = v → r < b) w x s :=
      guard q.ret (fun r m _ _ => (q.early r m).trans q.later)
    obtain ⟨t,route,nd,sub⟩ := join back q.nd miss p.first (fun e => (yv e).elim)
    have off := last_off q.ret mj (p.out free)
    exact ⟨t,route,nd,sub,fun m => (show j ∉ s ++ [i] by simp [off,p.later.ne.symm]) (sub.subset m)⟩
  have sub : [i].Sublist ((i::t) ++ [i]) := List.sublist_append_right ..
  exact ⟨[i],.cons ⟨p.begin_first q free,fun e => (yv e).elim⟩ (.nil _),by simp,sub,
    by simp [p.later.ne.symm]⟩

private theorem through (p : Entry rows h i j c x y z l)
    (q : Entry rows h a b c x w v s) (free : HalfBridgeFree (Before rows) 6)
    (mi : i ∉ s.tail.dropLast) (mj : j ∉ s.tail.dropLast) (jb : j ≠ b)
    (endGuard : z = v → j < b) :
    ∃ t, Guarded rows (fun r u => u = v → r < b) w z t ∧ t.Nodup ∧
      t.length ≤ h+2 ∧ c ∉ t ∧ b ∉ t := by
  rcases end_cases s mj with miss|⟨t,rfl⟩
  · obtain ⟨t,route,nd,sub,out⟩ := enter p q free mi miss
    have clean : (t ++ [j]).Nodup :=
      List.nodup_append_comm.mpr (List.nodup_cons.mpr ⟨out,nd⟩)
    have bo : b ∉ s := fun m => ((q.early _ m).trans q.later).ne rfl
    have cOff : c ∉ t := fun m => (show c ∉ s ++ [i] by simp [q.off,p.third]) (sub.subset m)
    have bOff : b ∉ t := fun m => (show b ∉ s ++ [i] by simp [bo,(p.cross q free).symm]) (sub.subset m)
    have len := sub.length_le
    have := q.len
    simp only [List.length_append,List.length_singleton] at len
    exact ⟨t ++ [j],route.append (.cons ⟨p.last,endGuard⟩ (.nil _)),clean,
      by simp; omega,by simp [cOff,p.prev.ne],by simp [bOff,Ne.symm jb]⟩
  exact ⟨[j],.cons ⟨p.begin_second q free,endGuard⟩ (.nil _),by simp,
    by simp,by simp [p.prev.ne],by simp [Ne.symm jb]⟩

theorem Entry.obstruction (p : Entry rows h i j c x y z l)
    (q : Entry rows h a b c x w v s) (large : 2 ≤ h)
    (free : HalfBridgeFree (Before rows) (h+4)) (jb : j ≠ b)
    (order : Before rows c z v ∨ z = v ∧ j < b) :
    i ∈ s.tail.dropLast ∨ j ∈ s.tail.dropLast := by
  by_contra! miss
  have six : HalfBridgeFree (Before rows) 6 := fun _ bound => free (bound.trans (by omega))
  have endGuard : z = v → j < b := fun e =>
    (order.resolve_left (fun step => listBefore_ne step e)).2
  obtain ⟨t,path,nd,short,oc,ob⟩ := through p q six miss.1 miss.2 jb endGuard
  rcases order with step|⟨rfl,_⟩
  · have clean : (t ++ [c]).Nodup :=
      List.nodup_append_comm.mpr (List.nodup_cons.mpr ⟨oc,nd⟩)
    have walk := path.append (.cons ⟨step,fun _ => q.prev⟩ (.nil _))
    obtain ⟨d,bound,B,river,last⟩ := walk.bridge clean (by simp [ob,q.prev.ne.symm]) q.last
      (k := h+4) (by simp; omega)
    exact free bound B (by rw [river]; exact last rfl)
  obtain ⟨d,bound,B,river,last⟩ := path.bridge nd ob q.last (k := h+4) (by omega)
  exact free bound B (by rw [river]; exact last rfl)

end OnlineReachabilityPreservers.Detour.Interior
