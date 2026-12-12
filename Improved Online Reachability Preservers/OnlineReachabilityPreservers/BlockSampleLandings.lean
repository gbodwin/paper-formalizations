import OnlineReachabilityPreservers.BlockSampleRegularization

/-! An explicit test counting landing pieces, ignoring multiplicities of witnesses. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.BlockSample
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {I J V : Type*} [Fintype J] [DecidableEq V]

noncomputable def landings (paths : I → List V) (pieces : J → List V)
    (parent : J → I) (R : ℕ) (s : J × V) : Finset J := by
  classical
  exact univ.filter fun j => s.1 ≠ j ∧ parent s.1 = parent j ∧
    ∃ d ≤ R, ∃ (v : Fin (d+1) → V) (a : Fin d → J),
      (∀ t, parent s.1 ≠ parent (a t)) ∧ Function.Injective (parent ∘ a) ∧
      v 0 = s.2 ∧ v (Fin.last d) ∈ pieces j ∧
      Before paths (parent s.1) (v (Fin.last d)) s.2 ∧
      (∀ t, Before pieces (a t) (v t.castSucc) (v t.succ))

theorem landing_charges (paths : I → List V) (pieces : J → List V) (parent : J → I) (R : ℕ) :
    Charges paths pieces parent R id (landings paths pieces parent R) := by
  classical
  intro i j d ne same small v a other inj _ finish back steps
  refine ⟨(i,v 0),(j,v (Fin.last d)),Or.inl rfl,Or.inr (Or.inl rfl),?_⟩
  unfold landings
  exact mem_filter.mpr ⟨mem_univ _,ne,same,d,small,v,a,other,inj,rfl,finish,back,steps⟩

private theorem no_self (paths : I → List V) (pieces : J → List V) (parent : J → I) (R : ℕ)
    (s : J × V) : s.1 ∉ landings paths pieces parent R s := by
  classical
  intro h
  unfold landings at h
  exact (mem_filter.mp h).2.1 rfl

variable {n p k r : ℕ} {half : Bool} {rows : Fin p → List (Fin n)}

noncomputable def landingCount (half : Bool) (k : ℕ) (rows : Fin p → List (Fin n)) : ℕ :=
  let pieces := splitListPaths rows ((∑ i, (rows i).length)/p)
  ∑ s ∈ pieceIncidences pieces univ, (landings rows pieces Sigma.fst (radius half k) s).card

theorem budget_of_landings (few : 2*landingCount half k rows ≤ r*∑ i, (rows i).length) :
    budget half k r rows := by
  classical
  let pieces := splitListPaths rows ((∑ i, (rows i).length)/p)
  refine ⟨id,landings rows pieces Sigma.fst (radius half k),?_,few,landing_charges ..⟩
  exact fun s _ => no_self rows pieces Sigma.fst _ s

end OnlineReachabilityPreservers.BlockSample
