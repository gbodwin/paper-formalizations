import OnlineReachabilityPreservers.GroveRotate
import OnlineReachabilityPreservers.GroveErase
import OnlineReachabilityPreservers.GroveAverage
import OnlineReachabilityPreservers.BeaconPurge

/-! On each row, cover the reversible comparisons by a rooted forest.
The direction away from its roots need not agree with the path order. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Grove
open Finset Equiv
local notation "Before" => SourceAudit.BeforeIn
variable {V I : Type*} [LinearOrder V] {rows : I → List V} {h : ℕ}

def Forest (rows : I → List V) (h : ℕ) : Prop :=
  ∃ (E : I → V → V → Prop) (rank : I → V → ℕ),
    (∀ i x y, E i x y → rank i x < rank i y) ∧
    (∀ i x y z, E i x z → E i y z → x = y) ∧
    ∀ i x y, Back rows h i x y → E i x y ∨ E i y x

theorem UniqueStart.forest (one : UniqueStart rows h) : Forest rows h :=
  ⟨Back rows h,fun i v => (rows i).idxOf v,fun _ _ _ m => m.1.2.2,one,fun _ _ _ m => .inl m⟩

theorem prune [Fintype I] [Fintype V] (ss : ∀ i, (rows i).Nodup) (forest : Forest rows h) :
    ∃ kept, (∀ i, List.Sublist (kept i) (rows i)) ∧
      7*(∑ i, (rows i).length) ≤ 12*(∑ i, (kept i).length) ∧ NoCycle kept h := by
  classical
  obtain ⟨E,rank,inc,single,cover⟩ := forest
  let sign (i : I) (x y : V) := decide (Before rows i x y)
  choose D cost valid using fun i => erase (sign i) (rank i) (inc i) (single i) (rows i).toFinset
  obtain ⟨f,price⟩ := average D (fun i => (rows i).length)
    (fun i => by simpa only [List.toFinset_card_of_nodup (ss i)] using cost i)
  let F := univ.biUnion fun i => (D i f).image (fun x => (i,x))
  have paid : F.card ≤ ∑ i, (D i f).card :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
  let kept := erasePieceIncidences rows F
  have sub := erasePieceIncidences_sublist rows F
  have avoid {i x} (mem : x ∈ kept i) : x ∉ D i f := fun hit =>
    (mem_erasePieceIncidences.mp mem).2 (mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨x,hit,rfl⟩⟩)
  refine ⟨kept,sub,?_,no_cycle f ?_⟩
  · have mass : (∑ i, (rows i).length) ≤ (∑ i, (kept i).length) + F.card :=
      (erasePieceIncidences_mass_add_loss ss univ F).symm.trans_le
        (Nat.add_le_add le_rfl (card_le_card inter_subset_right))
    omega
  rintro i x y ⟨xy,a,back,nd,off,len⟩
  have step := listBefore_of_sublist (ss i) (sub i) xy
  have mx := List.mem_toFinset.mpr step.1
  have my := List.mem_toFinset.mpr step.2.1
  rcases cover i x y ⟨step,a,back.lift ss sub,nd,off,len⟩ with forward|reverse
  · have cmp := valid i f x mx y my forward (avoid xy.1) (avoid xy.2.1)
    simpa [Rise,sign,step] using cmp
  have cmp := valid i f y my x mx reverse (avoid xy.2.1) (avoid xy.1)
  have ne : ¬ Before rows i y x := fun p => lt_asymm step.2.2 p.2.2
  simpa [Rise,sign,ne] using cmp

end OnlineReachabilityPreservers.Detour.Grove
