import OnlineReachabilityPreservers.ArcReverse

/-! Use a return against an earlier arrival, with no global intersection hypothesis. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Arc
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [LinearOrder I] [DecidableEq V] {rows : I → List V}
  {i j a b : I} {x y z w : V} {f : I → Fin 2}

theorem reject (free : HalfBridgeFree (Before rows) 6)
    (rev : Reverse rows f i x y) (live : f i = 1) (on : f j = 1)
    (ij : i < j) (clear : Clear rows i j y) (yz : Before rows j y z) (mem : x ∈ rows i)
    {t} (tail : Guarded rows (fun b v => v = z → b < j) x z t)
    (short : t.length ≤ 2) (nd : t.Nodup) (outside : j ∉ t)
    (active : ∀ a ∈ t, a ≠ i ∧ f a = 1) : False := by
  obtain ⟨l,path,simple,len,used⟩ := back free rev live on clear yz mem
  have disj : ∀ a ∈ l, ∀ b ∈ t, a ≠ b := by
    intro a lhit b rhit eq
    subst b
    obtain ⟨ne,one⟩ := active a rhit
    have := (used a lhit).resolve_left ne
    omega
  have off : j ∉ l := fun hit => by
    have := (used j hit).resolve_left ij.ne.symm
    omega
  obtain ⟨d,size,B,river,last⟩ := (path.append tail).bridge
    (List.nodup_append.mpr ⟨simple,nd,disj⟩)
    (by simp [off,outside]) yz (k := 6) (by rw [List.length_append]; omega)
  exact free size B (by rw [river]; exact last rfl)

theorem triangle (free : HalfBridgeFree (Before rows) 6)
    (rev : Reverse rows f i x y) (live : f i = 1) (on : f j = 1) (third : f a = 1)
    (ij : i < j) (ai : a ≠ i) (aj : a ≠ j) (clear : Clear rows i j y)
    (xy : Before rows i x y) (yz : Before rows j y z) (xz : Before rows a x z) : False := by
  have lt : a < j := lt_of_le_of_ne (le_of_not_gt fun l =>
    free (by decide) (threeListBridge ij.ne ai aj xy yz xz) l) aj
  exact reject free rev live on ij clear yz xy.1 (t := [a])
    (.cons ⟨xz,fun _ => lt⟩ (.nil _)) (by simp) (by simp) (by simp [aj.symm])
    (by simpa using And.intro ai third)

end OnlineReachabilityPreservers.Detour.Arc
