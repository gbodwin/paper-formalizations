import OnlineReachabilityPreservers.GroveForest

/-! The margin in 7/12 over 4/7 allows a preliminary deletion. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Grove
open Finset
variable {V I : Type*} [LinearOrder V] [Fintype I] {rows : I → List V} {h : ℕ}

def Near (rows : I → List V) (h : ℕ) : Prop :=
  ∃ mid, (∀ i, List.Sublist (mid i) (rows i)) ∧
    48*(∑ i, (rows i).length) ≤ 49*(∑ i, (mid i).length) ∧ Forest mid h

theorem Forest.near (forest : Forest rows h) : Near rows h :=
  ⟨rows,fun _ => List.Sublist.refl _,by omega,forest⟩

theorem core [Fintype V] (ss : ∀ i, (rows i).Nodup) (near : Near rows h) :
    ∃ kept, (∀ i, List.Sublist (kept i) (rows i)) ∧
      4*(∑ i, (rows i).length) ≤ 7*(∑ i, (kept i).length) ∧ NoCycle kept h := by
  obtain ⟨mid,sub,share,ok⟩ := near
  obtain ⟨kept,part,mass,done⟩ := prune (fun i => (sub i).nodup (ss i)) ok
  exact ⟨kept,fun i => (part i).trans (sub i),by omega,done⟩

end OnlineReachabilityPreservers.Detour.Grove
