import OnlineReachabilityPreservers.ButtressGrowth
import OnlineReachabilityPreservers.SplitProfileSizes

/-! Failure forces growth from every point of one common set. At
half cutoff six with linear rows every attachment adds eleven cells. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Buttress
open Finset IncidenceSample
variable {p n k d w : ℕ} {half : Bool} {rows : Fin p → List (Fin n)}

def loss (w d : ℕ) := 392*(1*(16*(1+w*d)*(1+w*d)))

def Forest (half : Bool) (k d : ℕ) (rows : Fin p → List (Fin n)) :=
  ∃ S ⊆ cells rows, (cells rows).card < 2*S.card ∧
    ∀ x ∈ S, Grow (splitSets half k rows) S (d+1) {x}

theorem forest (nd : ∀ j, (rows j).Nodup)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass rows) (long : p ≤ mass rows)
    (width : ∀ e ∈ splitSets half k rows, e.card ≤ w+1)
    (bad : ¬ Result half k n p (mass rows) (loss w d)) :
    Forest half k d rows := by
  obtain ⟨S,sub,big,ok⟩ := necessary nd (by decide : 0 < 1)
    (by omega : 0 < 1+w*d) (by omega : 0 < 1+w*d) hn hp dense long bad
  refine ⟨S,sub,big,fun x on => grow ok (by decide) width (singleton_subset_iff.mpr on) _ ?_⟩
  rw [card_singleton,Nat.mul_succ]
  omega

theorem treeTest (nd : ∀ j, (rows j).Nodup)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass rows) (long : p ≤ mass rows)
    (miss : ¬ Forest half k d rows) :
    Result half k n p (mass rows) (loss (2*k-1) d) := by
  refine Classical.byContradiction fun bad => miss (forest nd hn hp dense long ?_ bad)
  intro e m
  obtain ⟨j,_,_,eq⟩ := splitSets_size nd m
  omega

theorem six (nd : ∀ j, (rows j).Nodup) (one : LinearRows rows)
    (free : HalfBridgeFree (SourceAudit.BeforeIn rows) 6)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass rows) (long : p ≤ mass rows)
    (bad : ¬ Result true 6 n p (mass rows) (loss 11 d)) :
    ∃ S ⊆ cells rows, (cells rows).card < 2*S.card ∧ 1+11*(d+1) ≤ S.card ∧
      ∀ x ∈ S, Grow (splitSets true 6 rows) S (d+1) {x} := by
  have exactSize := splitSets_half_six nd one free
  obtain ⟨S,part,big,growth⟩ := forest nd hn hp dense long (fun e m => (exactSize e m).le) bad
  obtain ⟨x,on⟩ := card_pos.mp (show 0 < S.card by omega)
  have count := size (w := 11) (growth x on) (singleton_nonempty x) (fun e m => (exactSize e m).ge)
  exact ⟨S,part,big,by simpa using count,growth⟩

end OnlineReachabilityPreservers.Buttress
