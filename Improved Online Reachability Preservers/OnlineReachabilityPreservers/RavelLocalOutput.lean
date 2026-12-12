import OnlineReachabilityPreservers.RavelLocal

/-! The common cut survives rescaling to the final mean, even though
the exceptional classes were chosen independently for each occurrence. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D C : ℕ} {K : Type*} [Fintype K] [DecidableEq K]

/-- The matching test may be run on any subfamily of ordered sublists.
The number of passing occurrences is compared with the original mass. -/
theorem regularization_list_output_average_half_six_of_local_cuts
    (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ Ravel.total rows) (long : p ≤ Ravel.total rows)
    (work : Fin p → List (Fin n)) (sub : ∀ i, (work i).Sublist (rows i))
    (key : Fin p × Fin n → K) (pos : 0 < h)
    (many : Ravel.total rows ≤ C*(Ravel.sheltered work key (Ravel.total work/p) h D).card) :
    let M := Ravel.total rows
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ Ravel.sharedLoss (C*(4*h)) D*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  intro M
  let L := Ravel.total work / p
  let A := C*(4*h)
  have sw (i) := (sub i).nodup (ss i)
  obtain ⟨kept,inside,gain,cert⟩ := Ravel.local_cut sw pos L D key
  let H := Ravel.total kept
  have low : M ≤ A*H := by
    rw [show A = C*(4*h) from rfl,mul_assoc]
    exact many.trans (Nat.mul_le_mul_left _ gain)
  have room : H ≤ Ravel.total work := sum_le_sum fun i _ => (inside i).length_le
  have cap : Ravel.total work ≤ M := sum_le_sum fun i _ => (sub i).length_le
  have nd (i) := (inside i).nodup (sw i)
  by_cases big : max n p ≤ H
  · obtain ⟨nh,ph⟩ := max_le_iff.mp big
    have ok : HalfBridgeFree (Before kept) 6 :=
      localOrderAdmissible_of_sublist (half := true) ss (fun i => (inside i).trans (sub i)) free
    have scale : L ≤ 2*A*(H/p) := Ravel.ratio hp ph (cap.trans low)
    have bound (a : Fin p × Fin n) (on : a ∈ pieceIncidences kept univ) :
        Ravel.width kept (H/p) a.1 a.2 ≤ (4*A+1)*D := by
      obtain ⟨B,lim,fit⟩ := cert _ _ (mem_pieceIncidences.mp on).2
      have good (j) : (Ravel.without work key B j).Nodup := List.filter_sublist.nodup (sw j)
      exact (Ravel.restricted (Nat.div_pos (ph.trans room) hp) (Nat.div_pos ph hp)
        scale good fit).trans (Nat.mul_le_mul_left _ lim)
    have budget : Ravel.load kept (H/p) ≤ ((4*A+1)*D)*H := by
      have paid := sum_le_sum bound
      rw [sum_const,smul_eq_mul,pieceIncidences_card nd,mul_comm (∑ i, (kept i).length)] at paid
      exact paid
    obtain ⟨v,hv,q,hq,clean,simple,good,lo,hi,caps⟩ :=
      regularization_list_output_average_half_six_of_relay_matching kept nd ok hn hp nh ph budget
    refine ⟨v,hv,q,hq,clean,simple,good,?_,hi.trans (room.trans cap),caps⟩
    rw [Ravel.sharedLoss,mul_assoc]
    exact low.trans (Nat.mul_le_mul_left _ lo)
  have factor : A ≤ Ravel.sharedLoss A D := by
    unfold Ravel.sharedLoss Ravel.loss
    exact Nat.le_mul_of_pos_right _ (by positivity)
  exact regularization_list_output_average_of_linear_mass_with_factor (k := 6) true hn hp dense long
    (low.trans (Nat.mul_le_mul factor (le_of_not_ge big)))

theorem regularization_literal_output_average_half_six_of_local_cuts
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ Ravel.total rows)
    (work : Fin p → List (Fin n)) (sub : ∀ i, (work i).Sublist (rows i))
    (key : Fin p × Fin n → K) (pos : 0 < h)
    (many : Ravel.total rows ≤ C*(Ravel.sheltered work key (Ravel.total work/p) h D).card) :
    let M := Ravel.total rows
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v), Function.Injective clean ∧
      (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (18*Ravel.sharedLoss (C*(4*h)) D)*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨v,hv,q,hq,out,inj,ne,nd,ok,mass,cap,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention (half := true)
      (retention := Ravel.sharedLoss (C*(4*h)) D) rows distinct (fun i => (valid i).1)
      (fun i => (valid i).2) free (by decide) hn hp dense
      (fun long => regularization_list_output_average_half_six_of_local_cuts rows
        (fun i => (valid i).2) free hn hp dense long work sub key pos many)
  exact ⟨v,hv,q,hq,out,inj,fun i => ⟨ne i,nd i⟩,ok,mass,cap,caps⟩

end OnlineReachabilityPreservers
