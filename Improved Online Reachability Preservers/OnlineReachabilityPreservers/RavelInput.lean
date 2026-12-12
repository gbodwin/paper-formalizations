import OnlineReachabilityPreservers.RavelAllowance

/-! Uniform retention at output averages for a linear two-return block count. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p D : ℕ}

def Ravel.loss (D : ℕ) := 10000000000000 * (200 * (1 + 2*D))

theorem regularization_list_output_average_half_six_of_relay_budget
    (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (few : Ravel.budget rows ((∑ i, (rows i).length)/p) ≤ D*(∑ i, (rows i).length)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ Ravel.loss D*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨kept,sub,_,ok,unique,credit,safe⟩ := exists_half_six_row_endpoint_repair rows ss free
  refine regularization_list_output_average_half_six_of_landing_keys rows ss free hn hp dense long
    (by omega : 0 < 200*(1+2*D)) ⟨kept,sub,unique,safe,credit,?_⟩
  have bound := Ravel.allowance (Nat.div_pos long hp) ss sub ok unique safe
  rw [mul_assoc 200,add_mul,one_mul,mul_assoc 2]
  exact Nat.mul_le_mul_left _ (bound.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ few) _))

theorem regularization_literal_output_average_half_six_of_relay_budget
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (few : Ravel.budget rows ((∑ i, (rows i).length)/p) ≤ D*(∑ i, (rows i).length)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 6 ∧
      M ≤ (18*Ravel.loss D)*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨v,hv,q,hq,out,inj,ne,nd,ok,mass,cap,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention (half := true)
      (retention := Ravel.loss D) rows distinct (fun i => (valid i).1)
      (fun i => (valid i).2) free (by decide) hn hp dense
      (fun long => regularization_list_output_average_half_six_of_relay_budget rows
        (fun i => (valid i).2) free hn hp dense long few)
  exact ⟨v,hv,q,hq,out,inj,fun i => ⟨ne i,nd i⟩,ok,mass,cap,caps⟩

end OnlineReachabilityPreservers
