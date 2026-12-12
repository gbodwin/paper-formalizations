import OnlineReachabilityPreservers.GladeBudget

/-! The retained comparisons that admit short returns increase a common order. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Glade
open Finset
variable {V I : Type*} [LinearOrder V] [Fintype I] [Fintype V] {rows : I → List V} {h : ℕ}

theorem prune (ss : ∀ i, (rows i).Nodup) (h : ℕ) :
    ∃ kept, (∀ i, List.Sublist (kept i) (rows i)) ∧
      24*(∑ i, (rows i).length) ≤ 24*(∑ i, (kept i).length) +
        (∑ i, weight (pairs rows h i)) ∧ NoCycle kept h := by
  classical
  obtain ⟨f,D,price,valid⟩ := average (pairs rows h) (fun i v => (rows i).idxOf v)
    (fun _ _ m => (mem_pairs.mp m).1.2.2)
  let F := univ.biUnion fun i => (D i).image (fun x => (i,x))
  have paid : F.card ≤ ∑ i, (D i).card :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
  let kept := erasePieceIncidences rows F
  have sub := erasePieceIncidences_sublist rows F
  have avoid {i x} (mem : x ∈ kept i) : x ∉ D i := fun hit =>
    (mem_erasePieceIncidences.mp mem).2 (mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨x,hit,rfl⟩⟩)
  refine ⟨kept,sub,?_,Grove.no_cycle f ?_⟩
  · have mass : (∑ i, (rows i).length) ≤ (∑ i, (kept i).length) + F.card :=
      (erasePieceIncidences_mass_add_loss ss univ F).symm.trans_le
        (Nat.add_le_add le_rfl (card_le_card inter_subset_right))
    omega
  rintro i x y ⟨xy,a,back,nd,off,len⟩
  have step := listBefore_of_sublist (ss i) (sub i) xy
  exact valid i (x,y) (mem_pairs.mpr ⟨step,a,back.lift ss sub,nd,off,len⟩)
    (avoid xy.1) (avoid xy.2.1)

theorem core (ss : ∀ i, (rows i).Nodup) (budget : Budget rows h) :
    ∃ kept, (∀ i, List.Sublist (kept i) (rows i)) ∧
      4*(∑ i, (rows i).length) ≤ 7*(∑ i, (kept i).length) ∧ NoCycle kept h := by
  obtain ⟨mid,sub,share⟩ := budget
  obtain ⟨kept,part,mass,done⟩ := prune (fun i => (sub i).nodup (ss i)) h
  exact ⟨kept,fun i => (part i).trans (sub i),by omega,done⟩

end OnlineReachabilityPreservers.Detour.Glade
