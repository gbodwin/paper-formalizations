import GreedyShortcuts.ChainCoverPackedRequests

/-! The auxiliary solver request is the residual-flow model with one
extra supply vertex. The two representations preserve optima and row order. -/
namespace GreedyShortcuts.ChainCoverFlow.PriceInput

open Finset
open GreedyShortcuts.FlowPriceTransport

namespace AuxiliaryModel

variable {n : ℕ}

def request (r : List (Sweep.Arc n)) : Request (n+1) :=
  ⟨auxiliaryArcs r,auxiliarySupply n⟩

def edge (r : List (Sweep.Arc n)) (u v : Fin n) : Prop :=
  ∃ c : ℤ, (⟨u,v,c⟩ : Sweep.Arc n) ∈ r

private def startArc (n : ℕ) (v : Fin n) : BoundedArc (n+1) :=
  ⟨⟨Fin.last n,v.castSucc,0⟩,n⟩

private def innerArc (n : ℕ) (a : Sweep.Arc n) : BoundedArc (n+1) :=
  ⟨⟨a.tail.castSucc,a.head.castSucc,a.cost⟩,n⟩

private theorem mem_request_arcs (r : List (Sweep.Arc n)) (a : BoundedArc (n+1)) :
    a ∈ (request r).arcs ↔ (∃ v : Fin n, startArc n v = a) ∨
      ∃ b ∈ r, innerArc n b = a := by
  change a ∈ (List.finRange n).map (startArc n) ++ r.map (innerArc n) ↔ _
  simp only [List.mem_append,List.mem_map,List.mem_finRange,true_and]

theorem endpoints_injective (r : List (Sweep.Arc n))
    (h : (r.map (fun a => (a.tail,a.head))).Nodup) : Function.Injective (request r).ends :=
  Request.ends_injective_of_nodup (request r) (auxiliaryArcs_endpoints_nodup r h)

theorem capacity_start (r : List (Sweep.Arc n)) (h : Function.Injective (request r).ends)
    (v : Fin n) : (request r).capacity (Fin.last n) v.castSucc = n :=
  (request r).capacity_of_arc h ((mem_request_arcs r (startArc n v)).mpr (Or.inl ⟨v,rfl⟩))

theorem capacity_into_source (r : List (Sweep.Arc n)) (u : Fin (n+1)) :
    (request r).capacity u (Fin.last n) = 0 := by
  apply (request r).matrix_missing
  rintro ⟨i,hi⟩
  have hm : (request r).atRow i ∈ (request r).arcs := List.getElem_mem i.isLt
  rcases (mem_request_arcs r _).mp hm with ⟨v,hv⟩ | ⟨b,_,hb⟩
  · have h := congrArg Prod.snd hi
    change ((request r).atRow i).arc.head = Fin.last n at h
    rw [← hv] at h
    exact v.castSucc_ne_last h
  · have h := congrArg Prod.snd hi
    change ((request r).atRow i).arc.head = Fin.last n at h
    rw [← hb] at h
    exact b.head.castSucc_ne_last h

theorem capacity_inner (r : List (Sweep.Arc n)) (h : Function.Injective (request r).ends)
    (u v : Fin n) [Decidable (edge r u v)] :
    (request r).capacity u.castSucc v.castSucc = (if edge r u v then n else 0) := by
  by_cases he : edge r u v
  · obtain ⟨c,hc⟩ := he
    have hrow := (request r).capacity_of_arc h ((mem_request_arcs r _).mpr
      (Or.inr ⟨(⟨u,v,c⟩ : Sweep.Arc n),hc,rfl⟩))
    simpa only [innerArc,ite_eq_left (show edge r u v from ⟨c,hc⟩)] using hrow
  · rw [ite_eq_right he]
    apply (request r).matrix_missing
    rintro ⟨i,hi⟩
    have hm : (request r).atRow i ∈ (request r).arcs := List.getElem_mem i.isLt
    have ht := congrArg Prod.fst hi
    have hh := congrArg Prod.snd hi
    change ((request r).atRow i).arc.tail = u.castSucc at ht
    change ((request r).atRow i).arc.head = v.castSucc at hh
    rcases (mem_request_arcs r _).mp hm with ⟨w,hw⟩ | ⟨a,ha,heq⟩
    · rw [← hw] at ht
      exact u.castSucc_ne_last ht.symm
    · rw [← heq] at ht hh
      have hat : a.tail = u := Fin.castSucc_injective n ht
      have hah : a.head = v := Fin.castSucc_injective n hh
      rcases a with ⟨x,y,c⟩
      change x = u at hat
      change y = v at hah
      subst x
      subst y
      exact he ⟨c,ha⟩

theorem matrix_into_source_zero (r : List (Sweep.Arc n)) {f : Fin (n+1) → Fin (n+1) → ℕ}
    (hf : (request r).MatrixFeasible f) (u : Fin (n+1)) : f u (Fin.last n) = 0 := by
  have hz := hf.1 u (Fin.last n)
  rw [capacity_into_source] at hz
  omega

theorem supply_inner (r : List (Sweep.Arc n)) (v : Fin n) :
    (request r).supply[v.castSucc.val] = -1 := by
  change (auxiliarySupply n)[v.castSucc.val] = -1
  rw [auxiliarySupply,Vector.getElem_ofFn]
  change (if v.castSucc = Fin.last n then (n : ℤ) else -1) = -1
  exact ite_eq_right v.castSucc_ne_last

theorem supply_source (r : List (Sweep.Arc n)) :
    (request r).supply[(Fin.last n).val] = (n : ℤ) := by
  change (auxiliarySupply n)[(Fin.last n).val] = (n : ℤ)
  rw [auxiliarySupply,Vector.getElem_ofFn]
  change (if Fin.last n = Fin.last n then (n : ℤ) else -1) = (n : ℤ)
  exact ite_eq_left rfl

noncomputable def flowOfMatrix (r : List (Sweep.Arc n)) (h : Function.Injective (request r).ends)
    (f : Fin (n+1) → Fin (n+1) → ℕ) (hf : (request r).MatrixFeasible f) :
    FlowPriceTransport.Flow (edge r) where
  amount := fun u v => f u.castSucc v.castSucc
  start := fun v => f (Fin.last n) v.castSucc
  allowed := by
    classical
    intro u v hpos
    by_contra he
    have hcap := hf.1 u.castSucc v.castSucc
    rw [capacity_inner r h,ite_eq_right he] at hcap
    exact (Nat.not_lt_of_ge hcap) hpos
  amount_le := by
    classical
    intro u v
    have hu := hf.1 u.castSucc v.castSucc
    rw [capacity_inner r h] at hu
    rw [Fintype.card_fin]
    exact hu.trans (by split <;> omega)
  start_le := by
    intro v
    rw [Fintype.card_fin]
    exact (hf.1 _ _).trans_eq (capacity_start r h v)
  balance := by
    intro v
    have hb := hf.2 v.castSucc
    rw [supply_inner,Fin.sum_univ_castSucc,Fin.sum_univ_castSucc,
      matrix_into_source_zero r hf v.castSucc] at hb
    simp only [Nat.cast_zero,add_zero] at hb
    rw [← Nat.cast_sum,← Nat.cast_sum] at hb
    omega

def matrixOfFlow {r : List (Sweep.Arc n)} (f : FlowPriceTransport.Flow (edge r))
    (u v : Fin (n+1)) : ℕ :=
  Fin.lastCases 0 (fun y => Fin.lastCases (f.start y) (fun x => f.amount x y) u) v

theorem matrixOfFlow_into_source {r : List (Sweep.Arc n)} (f : FlowPriceTransport.Flow (edge r))
    (u : Fin (n+1)) : matrixOfFlow f u (Fin.last n) = 0 := by simp [matrixOfFlow]

theorem matrixOfFlow_start {r : List (Sweep.Arc n)} (f : FlowPriceTransport.Flow (edge r))
    (v : Fin n) : matrixOfFlow f (Fin.last n) v.castSucc = f.start v := by simp [matrixOfFlow]

theorem matrixOfFlow_inner {r : List (Sweep.Arc n)} (f : FlowPriceTransport.Flow (edge r))
    (u v : Fin n) : matrixOfFlow f u.castSucc v.castSucc = f.amount u v := by simp [matrixOfFlow]

theorem matrixOfFlow_feasible {r : List (Sweep.Arc n)} (h : Function.Injective (request r).ends)
    (f : FlowPriceTransport.Flow (edge r)) :
    (request r).MatrixFeasible (matrixOfFlow f) := by
  classical
  refine ⟨?_,?_⟩
  · intro u v
    induction v using Fin.lastCases with
    | last => simp only [matrixOfFlow_into_source,capacity_into_source,Nat.le_refl]
    | cast j =>
      induction u using Fin.lastCases with
      | last =>
        rw [matrixOfFlow_start,capacity_start r h]
        simpa only [Fintype.card_fin] using f.start_le j
      | cast i =>
        rw [matrixOfFlow_inner,capacity_inner r h]
        split
        · simpa only [Fintype.card_fin] using f.amount_le i j
        · exact Nat.eq_zero_of_not_pos (fun hpos => (by assumption : ¬ edge r i j)
            (f.allowed i j hpos)) |>.le
  · intro v
    induction v using Fin.lastCases with
    | last =>
      rw [supply_source,Fin.sum_univ_castSucc]
      simp only [matrixOfFlow_start,matrixOfFlow_into_source,Nat.cast_zero,
        Finset.sum_const_zero,add_zero,sub_zero,← Nat.cast_sum]
      exact_mod_cast (f.total_supply.trans (Fintype.card_fin n))
    | cast j =>
      rw [supply_inner,Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
      simp only [matrixOfFlow_inner,matrixOfFlow_start,matrixOfFlow_into_source,Nat.cast_zero,
        add_zero,← Nat.cast_sum]
      have hb := f.balance j
      omega

private def extendCost (cost : Fin n → Fin n → ℤ) (u v : Fin (n+1)) : ℤ :=
  Fin.lastCases 0 (fun y => Fin.lastCases 0 (fun x => cost x y) u) v

theorem matrix_cost (r : List (Sweep.Arc n)) (h : Function.Injective (request r).ends)
    (cost : Fin n → Fin n → ℤ) (hc : ∀ a ∈ r, a.cost = cost a.tail a.head)
    (f : Fin (n+1) → Fin (n+1) → ℕ) (hf : (request r).MatrixFeasible f) :
    (request r).MatrixCost f = ∑ u : Fin n, ∑ v : Fin n,
      (f u.castSucc v.castSucc : ℤ) * cost u v := by
  have hrow (i : (request r).Row) :
      ((request r).atRow i).arc.cost = extendCost cost ((request r).ends i).1 ((request r).ends i).2 := by
    have hm : (request r).atRow i ∈ (request r).arcs := List.getElem_mem i.isLt
    unfold Request.ends
    rcases (mem_request_arcs r _).mp hm with ⟨v,hv⟩ | ⟨a,ha,heq⟩
    · rw [← hv]
      simp [extendCost,startArc]
    · rw [← heq]
      simpa [extendCost,innerArc] using hc a ha
  rw [(request r).matrixCost_eq_sum h f hf (extendCost cost) hrow,Fin.sum_univ_castSucc]
  have hz : (∑ v, (f (Fin.last n) v : ℤ) * extendCost cost (Fin.last n) v) = 0 := by
    apply Finset.sum_eq_zero
    intro v _
    induction v using Fin.lastCases <;> simp [extendCost]
  rw [hz,add_zero]
  apply Finset.sum_congr rfl
  intro u _
  rw [Fin.sum_univ_castSucc]
  simp [extendCost]

theorem flowOfMatrix_optimal (r : List (Sweep.Arc n)) (h : Function.Injective (request r).ends)
    (cost : Fin n → Fin n → ℤ) (hc : ∀ a ∈ r, a.cost = cost a.tail a.head)
    (f : Fin (n+1) → Fin (n+1) → ℕ) (hf : (request r).MatrixOptimum f) :
    (flowOfMatrix r h f hf.1).IsMinCost cost := by
  intro g
  have hg := matrixOfFlow_feasible h g
  have hh := hf.2 (matrixOfFlow g) hg
  rw [matrix_cost r h cost hc f hf.1,matrix_cost r h cost hc _ hg] at hh
  simpa only [flowOfMatrix,matrixOfFlow_inner] using hh

theorem returned_optimum (r : List (Sweep.Arc n)) (h : Function.Injective (request r).ends)
    (cost : Fin n → Fin n → ℤ) (hc : ∀ a ∈ r, a.cost = cost a.tail a.head)
    (values : List ℕ) (hv : (request r).ReturnedOptimum values) :
    ∃ f : FlowPriceTransport.Flow (edge r), f.IsMinCost cost ∧
      values = serializeAuxiliary r f.start f.amount := by
  let R := request r
  obtain ⟨q,hq,ho⟩ := hv
  have hopt := (R.matrixOptimum_iff_rowsOptimum h q).mpr ho
  let f := flowOfMatrix r h (R.matrix q) hopt.1
  refine ⟨f,flowOfMatrix_optimal r h cost hc _ hopt,?_⟩
  have harr : R.serialize q = R.arcs.map (fun a => R.matrix q a.arc.tail a.arc.head) := by
    rw [Request.serialize,← List.ofFn_getElem_eq_map]
    apply congrArg List.ofFn
    funext i
    exact (R.matrix_atRow h q i).symm
  rw [hq,harr]
  simp only [R,request,auxiliaryArcs,List.map_append,List.map_map,Function.comp_def,
    serializeAuxiliary,flowOfMatrix,f]

end AuxiliaryModel
end GreedyShortcuts.ChainCoverFlow.PriceInput

namespace GreedyShortcuts.FlowPriceTransport.Flow

open Finset

variable {V W : Type*} [Fintype V] [Fintype W]
  {G : V → V → Prop} {H : W → W → Prop}

def pullback (e : V ≃ W) (he : ∀ x y, H (e x) (e y) ↔ G x y) (f : Flow H) :
    Flow G where
  amount := fun x y => f.amount (e x) (e y)
  start := fun x => f.start (e x)
  allowed := fun x y h => (he x y).mp (f.allowed _ _ h)
  amount_le := fun x y => (f.amount_le (e x) (e y)).trans_eq (Fintype.card_congr e).symm
  start_le := fun x => (f.start_le (e x)).trans_eq (Fintype.card_congr e).symm
  balance := by
    intro x
    have hb := f.balance (e x)
    rw [← e.sum_comp,← e.sum_comp] at hb
    exact hb

theorem pullback_cost (e : V ≃ W) (he : ∀ x y, H (e x) (e y) ↔ G x y)
    (f : Flow H) (gCost : V → V → ℤ) (hCost : W → W → ℤ)
    (hc : ∀ x y, gCost x y = hCost (e x) (e y)) :
    (∑ x, ∑ y, ((pullback e he f).amount x y : ℤ) * gCost x y) =
      ∑ u, ∑ v, (f.amount u v : ℤ) * hCost u v := by
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro x _
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro y _
  rw [hc]
  rfl

theorem pullback_optimal (e : V ≃ W) (he : ∀ x y, H (e x) (e y) ↔ G x y)
    {f : Flow H} (gCost : V → V → ℤ) (hCost : W → W → ℤ)
    (hc : ∀ x y, gCost x y = hCost (e x) (e y)) (hf : f.IsMinCost hCost) :
    (pullback e he f).IsMinCost gCost := by
  intro g
  have he' (x y : W) : G (e.symm x) (e.symm y) ↔ H x y := by
    simpa only [Equiv.apply_symm_apply] using (he (e.symm x) (e.symm y)).symm
  have hc' (x y : W) : hCost x y = gCost (e.symm x) (e.symm y) := by
    simpa only [Equiv.apply_symm_apply] using (hc (e.symm x) (e.symm y)).symm
  have h := hf (pullback e.symm he' g)
  rw [pullback_cost e.symm he' g hCost gCost hc'] at h
  rwa [pullback_cost e he f gCost hCost hc]

end GreedyShortcuts.FlowPriceTransport.Flow
