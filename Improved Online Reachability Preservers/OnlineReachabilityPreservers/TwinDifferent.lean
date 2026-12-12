import OnlineReachabilityPreservers.TwinEqual

/-! Recover a half-bridge record from its starting vertex and an earlier
external row. The first comparison starts exactly where the reverse ends. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Twin
open Harbor
local notation "Before" => SourceAudit.BeforeIn
variable {P : ℕ} {V : Type*} [DecidableEq V] {rows kept : Fin P → List V}
  {i j a b c : Fin P} {x y z w v : V} {f : Fin P → Fin 2} {g g₂ t : V → Fin 2} {h : ℕ}

private theorem different (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (kept i).Sublist (rows i))
    (large : 2 ≤ h) (free : HalfBridgeFree (Before rows) (h+4))
    (p : Record rows kept f g t h i j c x y z) (q : Record rows kept f g₂ t h a b c x w v)
    (zv : Before rows c z v) : False := by
  have pass {i u v} (step : Before kept i u v) : Before rows i u v :=
    listBefore_of_sublist (ss i) (sub i) step
  have six : HalfBridgeFree (Before kept) 6 :=
    localOrderAdmissible_of_sublist (half := true) (k := 6) ss sub
      (show HalfBridgeFree (Before rows) 6 from fun _ le => free (le.trans (by omega)))
  have jb : j ≠ b := by
    rintro rfl
    rcases listBefore_total (paths := rows) (i := j) (pass p.seen.last).2.1
      (pass q.seen.last).2.1 (listBefore_ne zv) with h|h
    · exact p.clear h q.on
    exact q.clear h p.on
  have ib := Arc.cross six q.seen.lt p.seen.first q.seen.first q.seen.last.1 q.seen.clear
  have yv : y ≠ v := fun eq => by have := p.middle; rw [eq,q.final] at this; contradiction
  obtain ⟨l,rev,nd,len,dead⟩ := q.reverse
  have back : Guarded rows (fun r u => u = v → r < b) w x l :=
    rev.mono (fun {_ _ _} => pass) (by
      intro r u off eq
      rw [eq,q.seen.endOn] at off
      contradiction)
  have tail : Guarded rows (fun r u => u = v → r < b) x v [i,j,c] :=
    .cons ⟨pass p.seen.first,fun e => (yv e).elim⟩
      (.cons ⟨pass p.seen.last,fun e => (listBefore_ne zv e).elim⟩
        (.cons ⟨zv,fun _ => q.earlier⟩ (.nil _)))
  have off {r} (live : f r = 1) : r ∉ l := fun m => by rw [dead r m] at live; contradiction
  have out : b ∉ l ++ [i,j,c] := by simp [off q.seen.finish,ib.symm,jb.symm,q.earlier.ne.symm]
  have clean : (l ++ [i,j,c]).Nodup := by
    refine List.nodup_append.mpr ⟨nd,by simp [p.seen.lt.ne,p.third.symm,p.earlier.ne.symm],?_⟩
    intro r hr s hs eq
    subst r
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl
    · exact off p.seen.start hr
    · exact off p.seen.finish hr
    exact off p.active hr
  obtain ⟨d,small,B,river,last⟩ := (back.append tail).bridge clean out (pass q.seen.last)
    (k := h+4) (by simp; omega)
  exact free small B (by rw [river]; exact last rfl)

theorem recover_half (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (kept i).Sublist (rows i))
    (large : 2 ≤ h) (free : HalfBridgeFree (Before rows) (h+4))
    (p : Record rows kept f g t h i j c x y z) (q : Record rows kept f g₂ t h a b c x w v)
    (avoid : ∀ {u}, Before kept j y u → g u = 1)
    (avoid₂ : ∀ {u}, Before kept b w u → g₂ u = 1) :
    i = a ∧ y = w ∧ j = b ∧ z = v := by
  by_cases same : z = v
  · subst v
    have legal : HalfBridgeFree (Before kept) (h+4) :=
      localOrderAdmissible_of_sublist (half := true) (k := h+4) ss sub free
    obtain ⟨r,s,u⟩ := equal_end large legal p.seen q.seen (fun {_} => avoid) (fun {_} => avoid₂)
    exact ⟨r,s,u,rfl⟩
  rcases listBefore_total (paths := rows) p.on q.on same with f|f
  · exact (different ss sub large free p q f).elim
  exact (different ss sub large free q p f).elim

end OnlineReachabilityPreservers.Detour.Twin
