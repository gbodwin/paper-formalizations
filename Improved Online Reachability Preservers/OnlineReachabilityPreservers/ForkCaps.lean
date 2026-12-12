import OnlineReachabilityPreservers.ForkUniform

/-! Output-average caps from a length bound scaled to the input mass. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Fork
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p q k M W A B : ℕ}

def lossFactor (A B : ℕ) := A * (16*(Nat.log 2 (2*B*A)+1)) * 16

theorem caps (hn : 0<n) (hp : 0<p) (dense : n ≤ M) (long : p ≤ M)
    (cost : p*W ≤ B*M) (fit : q ≤ p)
    (rows : Fin q → List (Fin n)) (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) k)
    (mass : M ≤ A*∑ i, (rows i).length) (upper : (∑ i, (rows i).length) ≤ M)
    (cap : ∀ i, (rows i).length ≤ W) :
    ∃ v ≤ n, ∃ u ≤ p, ∃ clean : Fin u → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) k ∧
      M ≤ lossFactor A B*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  let K := ∑ i, (rows i).length
  have pos : 0<K := Nat.pos_of_mul_pos_left (hn.trans_le (dense.trans mass))
  have ratio : 2*q*W/K ≤ 2*B*A := by
    apply Nat.div_le_of_le_mul
    calc
      _ = 2*(q*W) := mul_assoc ..
      _ ≤ 2*(B*M) := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ fit).trans cost)
      _ ≤ 2*(B*(A*K)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ mass)
      _ = _ := by ring
  obtain ⟨r,hr,out,L,nd,ok,len,lower,small⟩ := uniform rows ss free pos cap
  let H := ∑ i, (out i).length
  have gain : M ≤ A * (16*(Nat.log 2 (2*B*A)+1)) * H := by
    rw [mul_assoc]
    exact mass.trans (Nat.mul_le_mul_left _ (lower.trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.log_mono_right ratio))))))
  by_cases enough : 4*n ≤ H
  · have charge : 2*(L*Fintype.card (Fin r)) ≤ 3*∑ i, (out i).length := by
      simp only [len,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm r L]
      omega
    obtain ⟨v,hv,u,hu,clean,simple,legal,keep,limit,capsOut⟩ :=
      regularization_list_output_average_full_of_length_bucket out nd ok (by simpa using hn)
        (by simpa using enough) (fun i => (len i).le) charge
    rw [Fintype.card_fin] at hv hu
    refine ⟨v,hv,u,hu.trans (hr.trans fit),clean,simple,legal,?_,limit.trans (small.trans upper),capsOut⟩
    unfold lossFactor
    rw [mul_assoc _ 16]
    exact gain.trans (Nat.mul_le_mul_left _ keep)
  apply regularization_list_output_average_of_linear_mass_with_factor (k := k) false hn hp dense long
  unfold lossFactor
  rw [mul_assoc _ 16]
  exact gain.trans (Nat.mul_le_mul_left _ (by omega))

end OnlineReachabilityPreservers.Detour.Fork
