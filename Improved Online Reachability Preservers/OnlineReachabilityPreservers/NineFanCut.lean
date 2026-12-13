import OnlineReachabilityPreservers.NineFanGrid

/-! Positions supporting no grid can be used to select a
single subfamily on which one of the original terminal tests always fails. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.NineFan
open Finset Detour TerminalCut TerminalNine Comparison
local notation "Before" => SourceAudit.BeforeIn
variable {n p h t : ℕ} {rows part : Family n p} {i R S : Fin p} {v x u y : Fin n}
  {a b : List (Fin p)}

def rate (t : ℕ) := 336*t

open scoped Classical in
noncomputable def outside (rows : Family n p) (t : ℕ) (i : Fin p) :=
  (rows i).filter fun v => decide (¬ Grid rows i v t)

theorem extract (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 9)
    (pos : 0 < t) :
    ∃ out : Family n p, (∀ i, (out i).Sublist (rows i)) ∧
      mass (outside rows t) ≤ rate t * mass out ∧ Sparse out 1 := by
  classical
  let h := 2*(14*t)
  let A := outside rows t
  have incl (i) : (A i).Sublist (rows i) := List.filter_sublist
  have pick (i : Fin p) (v : Fin n) :
      ∃ (m : Need) (B : Finset (Fin p)), i ∉ B ∧ B.card ≤ h ∧ (v ∈ A i → ¬ Has rows i v B m) := by
    by_cases hit : v ∈ A i
    · have bad : ¬ Grid rows i v t := of_decide_eq_true (List.mem_filter.mp hit).2
      have lack : ¬ Rich rows i v h := fun many => bad (grid free many)
      unfold Rich at lack
      push Not at lack
      obtain ⟨B,off,size,m,no⟩ := lack
      exact ⟨m,B,off,size,fun _ => no⟩
    exact ⟨.small,∅,by simp,by simp,fun m => (hit m).elim⟩
  choose kind B clear bound absent using pick
  let group (m : Need) (i : Fin p) := (A i).filter fun v => decide (kind i v = m)
  have sum (i : Fin p) (l : List (Fin n)) :
      (∑ m : Need, (l.filter fun v => decide (kind i v = m)).length) = l.length := by
    induction l with
    | nil => simp
    | cons v l ih =>
      have step (m : Need) :
          ((v::l).filter fun z => decide (kind i z = m)).length =
            (l.filter fun z => decide (kind i z = m)).length + if kind i v = m then 1 else 0 := by
        by_cases eq : kind i v = m <;> simp [eq]
      simp_rw [step]
      rw [sum_add_distrib,ih]
      simp
  obtain ⟨m,_,best⟩ := exists_max_image (univ : Finset Need) (fun m => mass (group m))
    ⟨.small,mem_univ _⟩
  have many : mass A ≤ 3 * mass (group m) := by
    calc
      mass A = ∑ j : Need, mass (group j) := by
        unfold mass group
        rw [sum_comm]
        exact sum_congr rfl fun i _ => (sum i (A i)).symm
      _ ≤ ∑ _j : Need, mass (group m) := sum_le_sum best
      _ = _ := by rw [sum_const,card_univ,smul_eq_mul,show Fintype.card Need = 3 by decide]
  have step (i) : (group m i).Sublist (A i) := List.filter_sublist
  have sub i := (step i).trans (incl i)
  obtain ⟨out,inside,pay,off⟩ := cut_incidence Prod.fst
    (fun i => (sub i).nodup (ss i)) (show 0 < h by unfold h; omega)
    (fun a => B a.1 a.2) (fun a => clear _ _) (fun a => bound _ _)
  have under (i) := (inside i).trans (sub i)
  refine ⟨out,under,?_,sparse_of_avoid m ?_⟩
  · have paid := many.trans (Nat.mul_le_mul_left 3 pay)
    change mass A ≤ 3 * (4*h*mass out) at paid
    rw [← mul_assoc,show 3*(4*h) = rate t by unfold rate h; ring] at paid
    exact paid
  intro i v live witness
  obtain ⟨hit,eq⟩ := List.mem_filter.mp ((inside i).subset live)
  have same : kind i v = m := of_decide_eq_true eq
  have no := absent i v hit
  rw [same] at no
  exact no (lift_has ss under (off i v live) witness)

end OnlineReachabilityPreservers.NineFan
