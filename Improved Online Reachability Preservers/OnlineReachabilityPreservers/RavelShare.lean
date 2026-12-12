import OnlineReachabilityPreservers.RavelRestrict

/-! Keep only the sources admitting small matchings on the input.
No assumption on the sum of matching sizes at the other sources. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Ravel
open Finset
variable {n p C D L : ℕ} {rows : Fin p → List (Fin n)}

noncomputable def light (rows : Fin p → List (Fin n)) (L D : ℕ) :=
  (pieceIncidences rows univ).filter fun a => width rows L a.1 a.2 ≤ D

noncomputable def select (rows : Fin p → List (Fin n)) (L D : ℕ) (i : Fin p) :=
  (rows i).filter fun x => decide (width rows L i x ≤ D)

theorem selects (rows : Fin p → List (Fin n)) (L D : ℕ) :
    pieceIncidences (select rows L D) univ = light rows L D := by
  ext a
  simp only [mem_pieceIncidences,select,List.mem_filter,decide_eq_true_eq,light,mem_filter,
    mem_univ,true_and]

theorem share (ss : ∀ i, (rows i).Nodup) (hp : 0 < p) (long : p ≤ ∑ i, (rows i).length)
    (many : let M := ∑ i, (rows i).length
            M ≤ C*(light rows (M/p) D).card) :
    let M := ∑ i, (rows i).length
    let kept := select rows (M/p) D
    let K := ∑ i, (kept i).length
    M ≤ C*K ∧ K ≤ M ∧ (p ≤ K → load kept (K/p) ≤ ((4*C+1)*D)*K) := by
  intro M kept K
  have sub (i) : (kept i).Sublist (rows i) := List.filter_sublist
  have size : (pieceIncidences kept univ).card = K :=
    pieceIncidences_card (fun i => (sub i).nodup (ss i)) univ
  have keep : M ≤ C*K := by
    rw [← size,show kept = select rows (M/p) D from rfl,selects]
    exact many
  refine ⟨keep,sum_le_sum fun i _ => (sub i).length_le,?_⟩
  intro enough
  have cost (a) (ha : a ∈ pieceIncidences kept univ) :
      width kept (K/p) a.1 a.2 ≤ (4*C+1)*D := by
    have h : a ∈ light rows (M/p) D := (selects rows (M/p) D) ▸ ha
    exact (restricted (Nat.div_pos long hp) (Nat.div_pos enough hp)
      (ratio hp enough keep) ss sub).trans (Nat.mul_le_mul_left _ (mem_filter.mp h).2)
  have total := sum_le_sum cost
  rw [sum_const,smul_eq_mul,size,mul_comm K] at total
  exact total

end OnlineReachabilityPreservers.Ravel
