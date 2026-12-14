import OnlineReachabilityPreservers.ButtressRestriction

/-! Simultaneous resilience under deletions on both sides. The deletion
sets can be chosen after the core and the center have been fixed. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Buttress
open Finset IncidenceSample Peel
open scoped Classical
variable {n p k r g h : ℕ} {half : Bool} {rows : Fin p → List (Fin n)}

def Obstruction (half : Bool) (k r h g : ℕ) (rows : Fin p → List (Fin n)) :=
  ∃ S ⊆ cells rows, (cells rows).card < 2*S.card ∧ Resistant half k r h g rows S

theorem resistant (ph : 0 < h) (pg : 0 < g)
    (hit : Frequent half k r (16*h*g) rows
      (fun f : Trial p n h g => mask rows (Active f))) :
    Obstruction half k r h g rows := by
  obtain ⟨S,part,big,rich⟩ := hit
  refine ⟨S,part,big,?_⟩
  intro x on B D i v small few
  by_contra no
  have limit := rich x on
  apply limit.not_ge
  apply (joint ph pg x B D i v small few).trans
  refine Nat.mul_le_mul_left _ (card_le_card ?_)
  intro f m
  obtain ⟨yes,avoidance⟩ := control m
  exact mem_filter.mpr ⟨mem_univ _,mem_mask.mpr ⟨part on,yes⟩,
    fun star => no (liftStar (restrict avoidance) star)⟩

theorem masks (nd : ∀ j, (rows j).Nodup) (ph : 0 < h) (pg : 0 < g)
    (few : ¬ Obstruction half k r h g rows) :
    ∃ trial : Trial p n h g → Fin p → List (Fin n), (∀ i j, (trial i j).Nodup) ∧
      (∀ i, mass (trial i) ≤ mass rows) ∧ ¬ Frequent half k r (16*h*g) rows trial := by
  let trial := fun f : Trial p n h g => mask rows (Active f)
  have sub (f j) : (trial f j).Sublist (rows j) := List.filter_sublist
  exact ⟨trial,fun f j => (sub f j).nodup (nd j),
    fun f => sum_le_sum fun j _ => (sub f j).length_le,fun hit => few (resistant ph pg hit)⟩

theorem test (nd : ∀ j, (rows j).Nodup) (pos : 0 < r) (ph : 0 < h) (pg : 0 < g)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass rows) (long : p ≤ mass rows)
    (few : ¬ Obstruction half k r h g rows) :
    Result half k n p (mass rows) (392*(r*(16*h*g))) := by
  let _ : NeZero (2*h) := ⟨by omega⟩
  let _ : NeZero (2*g) := ⟨by omega⟩
  obtain ⟨trial,ss,cap,low⟩ := masks nd ph pg few
  exact indexed nd ss cap pos (by positivity) low hn hp dense long

theorem necessary (nd : ∀ j, (rows j).Nodup) (pos : 0 < r) (ph : 0 < h) (pg : 0 < g)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass rows) (long : p ≤ mass rows)
    (bad : ¬ Result half k n p (mass rows) (392*(r*(16*h*g)))) :
    Obstruction half k r h g rows :=
  Classical.byContradiction fun few => bad (test nd pos ph pg hn hp dense long few)

theorem distinctTest (distinct : Function.Injective rows) (valid : ∀ j, rows j ≠ [] ∧ (rows j).Nodup)
    (free : localOrderAdmissible half k rows) (two : 2 ≤ k)
    (pos : 0 < r) (ph : 0 < h) (pg : 0 < g)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass rows) (few : ¬ Obstruction half k r h g rows) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ out : Fin q → List (Fin v),
      Function.Injective out ∧ (∀ i, out i ≠ [] ∧ (out i).Nodup) ∧
      localOrderAdmissible half k out ∧
      mass rows ≤ 7056*(r*(16*h*g))*mass out ∧ mass out ≤ mass rows ∧ listOutputAverageCaps out := by
  let _ : NeZero (2*h) := ⟨by omega⟩
  let _ : NeZero (2*g) := ⟨by omega⟩
  obtain ⟨trial,ss,cap,low⟩ := masks (fun i => (valid i).2) ph pg few
  exact literal distinct valid free two ss cap pos (by positivity) low hn hp dense

end OnlineReachabilityPreservers.Buttress
