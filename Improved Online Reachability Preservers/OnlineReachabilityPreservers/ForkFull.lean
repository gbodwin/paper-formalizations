import OnlineReachabilityPreservers.ForkTrim
import OnlineReachabilityPreservers.ForkScale
import OnlineReachabilityPreservers.ForkCaps

/-! For full exclusion through h+5, h ≥ 2, the loss is logarithmic
in the fifth-power density ratio for each fixed h. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Fork
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h : ℕ}

def fullLoss (n p M h : ℕ) := lossFactor (128*h) (factor n p M (128*h))

theorem regularization_list_output_average_full_fork (rows : Fin p → List (Fin n))
    (ss : ∀ i, (rows i).Nodup) (large : 2 ≤ h) (free : BridgeFree (Before rows) (h+5))
    (hn : 0<n) (hp : 0<p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) (h+5) ∧
      M ≤ fullLoss n p M h*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  intro M
  let A := 128*h
  have ha : 0<A := by unfold A; omega
  by_cases small : M ≤ A * max n p
  · apply regularization_list_output_average_of_linear_mass_with_factor (k := h+5) false hn hp dense long
    apply small.trans
    apply Nat.mul_le_mul_right
    unfold fullLoss lossFactor
    exact (Nat.le_mul_of_pos_right A (by positivity)).trans (Nat.le_mul_of_pos_right _ (by decide))
  have an : A*n ≤ M := (Nat.mul_le_mul_left A (le_max_left n p)).trans (le_of_not_ge small)
  have ap : A*p ≤ M := (Nat.mul_le_mul_left A (le_max_right n p)).trans (le_of_not_ge small)
  let D := M/(A*n)
  let L := M/(A*p)
  let B := factor n p M A
  let W := B*(M/p)
  have two : 2 ≤ B := factor_two ha
  have wide : M/p ≤ W := Nat.le_mul_of_pos_left _ (by omega : 0 < B)
  have pos : 0 < W := (Nat.div_pos long hp).trans_le wide
  have budget : M ≤ p*W := by
    have t := twice hp (show p ≤ M from long)
    rw [mul_comm 2 p,mul_assoc] at t
    exact t.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ two))
  have cost : p*W ≤ B*M := by
    rw [show p*W = B*(p*(M/p)) by unfold W; ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_div_le ..)
  obtain ⟨base,sub,ok,one,rich,safe,mass⟩ := core ss free large D
  have nd (i) := (sub i).nodup (ss i)
  have far := scale hn hp ha an ap (farEnds_count nd ok one rich W L)
  obtain ⟨T,below,many,legal⟩ := select nd ok large safe mass pos an
    (by rw [← mul_assoc]; exact Nat.mul_div_le M _)
    (by rw [← mul_assoc]; exact Nat.mul_div_le M _) far
  obtain ⟨q,fit,out,simple,allowed,gain,upper,cap⟩ := trim nd hp budget long wide
    (sum_le_sum fun i _ => (sub i).length_le) T below many legal
  exact caps hn hp dense long cost fit out simple allowed gain upper cap

theorem regularization_literal_output_average_full_fork (rows : Fin p → List (Fin n))
    (distinct : Function.Injective rows) (ne : ∀ i, rows i ≠ []) (ss : ∀ i, (rows i).Nodup)
    (large : 2 ≤ h) (free : BridgeFree (Before rows) (h+5))
    (hn : 0<n) (hp : 0<p) (dense : n ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) (h+5) ∧
      M ≤ (18*fullLoss n p M h)*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean :=
  regularization_list_output_average_distinct_of_indexed_with_retention (half := false) (k := h+5)
    (retention := fullLoss n p (∑ i, (rows i).length) h)
    rows distinct ne ss free (by omega) hn hp dense
    (regularization_list_output_average_full_fork rows ss large free hn hp dense)

end OnlineReachabilityPreservers.Detour.Fork
