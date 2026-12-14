import OnlineReachabilityPreservers.InletCore

/-! Half cutoff six with doubly logarithmic loss outside the persistent core case. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Inlet
open Finset MixedBlock
local notation "Before" => SourceAudit.BeforeIn
variable {r h : ℕ}

theorem indexed {n p : ℕ} (pr : 0 < r) (ph : 0 < h)
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6) (hn : 0<n) (hp : 0<p)
    (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (good : ¬ Persistent rows r h) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ loss n p M r h*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  intro M
  by_contra missing
  apply good
  have packing : PersistentPacking rows := by
    by_contra absent
    obtain ⟨v,hv,q,hq,out,nd,ok,mass,cap,caps⟩ :=
      MixedBlock.indexed rows simple free hn hp dense long absent
    exact missing ⟨v,hv,q,hq,out,nd,ok,mass.trans
      (Nat.mul_le_mul_right _ (le_max_left _ _)),cap,caps⟩
  refine ⟨packing,?_⟩
  intro kept sub one safe lower
  have many : (∑ i, (kept i).length) < 2*∑ i, (gridMixed kept (M/p) i).card :=
    packing.1 kept sub one safe lower
  change M ≤ 10*∑ i, (kept i).length at lower
  rcases dichotomy (rows := kept) (M := M) pr ph (by omega) with core|⟨T,inside,ok,enough⟩
  · exact core
  have ss (i) := (sub i).nodup (simple i)
  have allowed : HalfBridgeFree (Before kept) 6 :=
    localOrderAdmissible_of_sublist (half := true) simple sub free
  obtain ⟨v,hv,q,hq,out,nd,free',mass,cap,caps⟩ :=
    Inlet.output (R := r*((4*h)*(4*h))) (by positivity) ss allowed one hn hp dense long
      (sum_le_sum fun i _ => (sub i).length_le) inside enough ok
  exact (missing ⟨v,hv,q,hq,out,nd,free',mass.trans
    (Nat.mul_le_mul_right _ (le_max_right _ _)),cap,caps⟩).elim

theorem literal {n p : ℕ} (pr : 0 < r) (ph : 0 < h)
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6)
    (hn : 0<n) (hp : 0<p) (dense : n ≤ ∑ i, (rows i).length) (good : ¬ Persistent rows r h) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 6 ∧
      M ≤ (18*loss n p M r h)*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨v,hv,q,hq,out,inj,ne,nd,ok,mass,cap,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention (half := true)
      (retention := loss n p (∑ i, (rows i).length) r h) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense
      (fun long => Inlet.indexed pr ph rows
        (fun i => (valid i).2) free hn hp dense long good)
  exact ⟨v,hv,q,hq,out,inj,fun i => ⟨ne i,nd i⟩,ok,mass,cap,caps⟩

end OnlineReachabilityPreservers.Inlet
