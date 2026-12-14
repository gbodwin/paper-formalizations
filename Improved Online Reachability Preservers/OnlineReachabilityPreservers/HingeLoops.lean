import OnlineReachabilityPreservers.HingeTest
import OnlineReachabilityPreservers.TangleCensus

/-! Exact lists of the exceptional returns for the two original budgets.
Path tests use walks on vertices, vertex tests use chains of distinct paths. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Hinge
open Finset Raffle Tangle SharedBins
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p k : ℕ} (rows : Fin p → List (Fin n))

abbrev LoopIndex (n p k : ℕ) :=
  Σ d : Fin (k+1), (Fin (d.val+2) → Fin n) × (Fin (d.val+1) → Fin p)

noncomputable def loops (k : ℕ) := (univ : Finset (LoopIndex n p k)).filter fun t =>
  let v := t.2.1
  let a := t.2.2
  Function.Injective a ∧ t.1.val+1 ≤ k-3 ∧
    (∀ l, Before rows (a l) (v l.castSucc) (v l.succ)) ∧ v 0 = v (Fin.last _) ∧
    ¬ ∀ l : Fin t.1.val, vq rows (v 0) ∣ vq rows (v l.succ.castSucc)

def chain (t : loops rows k) :=
  turns (fun l : Fin t.val.1.val => t.val.2.1 l.succ.castSucc) t.val.2.2

noncomputable def vertexCost (k : ℕ) := cost (chain rows (k := k)) (vq rows) (seeds p n)

theorem vertices_of_cost (h : 200 * vertexCost rows k ≤ seeds p n * mass rows) :
    Vertices rows k := by
  refine ⟨↥(loops rows k),inferInstance,chain rows,fun t => t.val.2.1 0,fun t => t.val.2.2 0,
    fun t => forest _ _ (mem_filter.mp t.property).2.1,?_,h⟩
  intro d v a inj len steps same
  by_cases good : ∀ l : Fin d, vq rows (v 0) ∣ vq rows (v l.succ.castSucc)
  · exact Or.inl good
  let b : LoopIndex n p k := ⟨⟨d,by omega⟩,v,a⟩
  have mem : b ∈ loops rows k := mem_filter.mpr ⟨mem_univ _,inj,len,steps,same,good⟩
  exact Or.inr ⟨⟨b,mem⟩,fun _ m => m,0,rfl,Or.inl rfl⟩

noncomputable def walks (k : ℕ) :=
  (univ ×ˢ (List.finite_length_le (Step (Fin p) (Fin n)) (k-3)).toFinset).filter
    (fun t : Step (Fin p) (Fin n) × List (Step (Fin p) (Fin n)) =>
      Before rows t.1.1 t.1.2.1 t.1.2.2 ∧ Tangle.Walk rows t.1.2.2 t.1.2.1 t.2 ∧
      Forest t.2 ∧ ¬ ∀ e ∈ t.2, pq rows t.1.1 ∣ pq rows e.1)

noncomputable def pathCost (k : ℕ) :=
  cost (fun t : walks rows k => t.val.2) (pq rows) (seeds n p)

theorem paths_of_cost (h : 200 * pathCost rows k ≤ seeds n p * mass rows) :
    Paths rows k := by
  refine ⟨↥(walks rows k),inferInstance,fun t => t.val.2,fun t => t.val.1.1,
    fun t => t.val.1.2.1,fun t => (mem_filter.mp t.property).2.2.2.1,?_,h⟩
  intro i a b es step back tree len
  by_cases good : ∀ e ∈ es, pq rows i ∣ pq rows e.1
  · exact Or.inl good
  have mem : ((i,a,b),es) ∈ walks rows k :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,by simpa only [Set.Finite.mem_toFinset,Set.mem_ofPred_eq] using len⟩,step,back,tree,good⟩
  exact Or.inr ⟨⟨_,mem⟩,fun _ m => m,(i,a,b),List.mem_cons_self,rfl,Or.inl rfl⟩

end OnlineReachabilityPreservers.Hinge
