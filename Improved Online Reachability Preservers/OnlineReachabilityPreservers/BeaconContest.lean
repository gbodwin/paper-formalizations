import OnlineReachabilityPreservers.BeaconBack

/-! Use a return against an earlier arrival, with no global intersection hypothesis. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Beacon
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [LinearOrder I] [DecidableEq V] {rows : I → List V}
  {i j a b : I} {x y z w : V} {f : I → Fin 2} {g : V → Fin 2} {h : ℕ}

theorem reject (free : HalfBridgeFree (Before rows) (h+4))
    (rev : Return rows f g h i x y) (live : f i = 1) (on : f j = 1)
    (ij : i < j) (visible : g z = 1) (yz : Before rows j y z)
    {t} (tail : Guarded rows (fun b v => v = z → b < j) x z t)
    (short : t.length ≤ 2) (nd : t.Nodup) (outside : j ∉ t)
    (active : ∀ a ∈ t, a ≠ i ∧ f a = 1) : False := by
  obtain ⟨l,path,simple,len,used⟩ := back rev live ij visible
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
    (by simp [off,outside]) yz (k := h+4) (by rw [List.length_append]; omega)
  exact free size B (by rw [river]; exact last rfl)

theorem triangle (free : HalfBridgeFree (Before rows) (h+4))
    (rev : Return rows f g h i x y) (live : f i = 1) (on : f j = 1) (third : f a = 1)
    (ij : i < j) (ai : a ≠ i) (aj : a ≠ j) (visible : g z = 1)
    (xy : Before rows i x y) (yz : Before rows j y z) (xz : Before rows a x z) : False := by
  have lt : a < j := lt_of_le_of_ne (le_of_not_gt fun l =>
    free (by omega) (threeListBridge ij.ne ai aj xy yz xz) l) aj
  exact reject free rev live on ij visible yz (t := [a])
    (.cons ⟨xz,fun _ => lt⟩ (.nil _)) (by simp) (by simp) (by simp [aj.symm])
    (by simpa using And.intro ai third)

end OnlineReachabilityPreservers.Detour.Beacon
