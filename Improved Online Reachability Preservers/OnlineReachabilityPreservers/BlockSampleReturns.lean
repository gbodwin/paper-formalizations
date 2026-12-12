import OnlineReachabilityPreservers.BlockSamplePieces
import OnlineReachabilityPreservers.FullReturnIncidenceCover

/-! Charge a crossed return to any participating cell and any participating group. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.BlockSample
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {I J C V : Type*}

def onReturn {d : ℕ} (i j : J) (v : Fin (d+1) → V) (a : Fin d → J) (s : J × V) : Prop :=
  s = (i,v 0) ∨ s = (j,v (Fin.last d)) ∨
    ∃ t, s = (a t,v t.castSucc) ∨ s = (a t,v t.succ)

def Charges [DecidableEq V] (parents : I → List V) (pieces : J → List V)
    (parent : J → I) (radius : ℕ) (key : J → C) (bad : J × V → Finset C) : Prop :=
  ∀ ⦃i j : J⦄ {d : ℕ}, i ≠ j → parent i = parent j → d ≤ radius →
    ∀ (v : Fin (d+1) → V) (a : Fin d → J),
      (∀ t, parent i ≠ parent (a t)) → Function.Injective (parent ∘ a) →
      v 0 ∈ pieces i → v (Fin.last d) ∈ pieces j →
      Before parents (parent i) (v (Fin.last d)) (v 0) →
      (∀ t, Before pieces (a t) (v t.castSucc) (v t.succ)) →
      ∃ s b, onReturn i j v a s ∧ onReturn i j v a b ∧ key b.1 ∈ bad s

theorem masked_safe [LinearOrder V] [DecidableEq C] {parents : I → List V}
    {pieces : J → List V} {parent : J → I} {radius : ℕ}
    {key : J → C} {bad : J × V → Finset C}
    (ss : ∀ i, (pieces i).Nodup) (hits : Charges parents pieces parent radius key bad)
    (S : Finset C) : NoCrossedParentReturnUpTo parents (masked pieces key bad S) parent radius := by
  intro i j d ne same short v a other inj start finish back steps
  obtain ⟨s,b,hs,hb,hit⟩ := hits ne same short v a other inj (mem_masked.mp start).1
    (mem_masked.mp finish).1 back (fun t => listBefore_of_sublist (ss _) List.filter_sublist (steps t))
  have live (x : J × V) (h : onReturn i j v a x) : x.2 ∈ masked pieces key bad S x.1 := by
    rcases h with rfl | rfl | ⟨t,rfl | rfl⟩
    · exact start
    · exact finish
    · exact (steps t).1
    · exact (steps t).2.1
  exact disjoint_left.mp (mem_masked.mp (live s hs)).2.2 (mem_masked.mp (live b hb)).2.1 hit

end OnlineReachabilityPreservers.BlockSample
