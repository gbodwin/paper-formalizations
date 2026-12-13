import OnlineReachabilityPreservers.TerminalCutBudget

/-! Original average upper degree through eight with no input cutoff loss. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.TerminalCut
open Detour Finset HalfCrossing
local notation "Before" => SourceAudit.BeforeIn
variable {p n k K D h t C : ℕ} {rows : Fin p → List (Fin n)}

theorem seven_budget (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 7)
    (pos : 0 < D) : Budgeted rows 7 D 120 := by
  have safe : NoCycle (removeOppositeIntersections rows) 1 := by
    intro i x y a step r _ off short
    cases r with
    | nil => exact listBefore_ne step rfl
    | @cons j _ _ _ b first tail =>
      have ne : i ≠ j := fun e => off (List.mem_cons.mpr (.inl e))
      have empty : b = [] := List.length_eq_zero_iff.mp (by rw [List.length_cons] at short; omega)
      subst b
      cases tail
      exact listBefore_ne step (removeOppositeIntersections_unique ss free (by decide) ne
        step.1 first.2.1 step.2.1 first.1)
  exact budgeted (k := 7) (t := 2) ss (removeOppositeIntersections_sublist rows)
    (removeOppositeIntersections_mass ss free (by decide)) free safe (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) pos

/-- With h layers, output through 2h+6 is available if the input
covers both the cycle pruning and the entrance/return splice. -/
theorem layers (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) K)
    (large : 0 < h) (prune : h*(h+1)+1 ≤ K) (range : k ≤ 2*h+6)
    (fit : k ≤ h+t+4) (base : k ≤ K) (budget : t+k ≤ K+2) (pos : 0 < D) :
    Budgeted rows k D (((4*h)^2)^h * (4*(t+1)) * 5) := by
  obtain ⟨core,sub,mass,safe⟩ := eliminate_half_cycles rows ss large
    (fun _ bound => free (bound.trans prune))
  have two : 2 ≤ K := by nlinarith
  exact budgeted ss sub mass free safe range fit base budget two large pos

theorem eight_budget (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 8)
    (pos : 0 < D) : Budgeted rows 8 D 245760 :=
  layers (k := 8) (h := 2) (t := 2) ss free (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) pos

/-- Upper degree at the starting average. The other three bounds of
Lemma 23 are not required of this intermediate system. -/
def UpperDegree (rows : Fin p → List (Fin n)) (k L : ℕ) : Prop :=
  let M := ∑ i, (rows i).length
  ∃ (size : Fin n → ℕ) (A : Finset (Σₗ v : Fin n, Fin (size v))) (out : Fin p → List A),
    A.card ≤ n ∧ (∀ i, ((out i).map (fun z => z.val.fst)).Sublist (rows i)) ∧
    (∀ i, (out i).Nodup) ∧ HalfBridgeFree (Before out) k ∧ Unique out ∧
    (∀ z, n * (occurrences (fun i => (out i).toFinset) z).card ≤ 4*M) ∧
    M ≤ L * (∑ i, (out i).length)

theorem upper_degree (hn : 0 < n) (dense : n ≤ ∑ i, (rows i).length)
    (all : ∀ D, 0 < D → Budgeted rows k D C) {L : ℕ} (cost : 5*C ≤ 3*L) :
    UpperDegree rows k L := by
  let M := ∑ i, (rows i).length
  change n ≤ M at dense
  let D := 4 * M / n
  have pos : 0 < D := Nat.div_pos (by omega) hn
  have bottom : 3 * M ≤ n * D := by
    have eq := Nat.mod_add_div (4*M) n
    have small := Nat.mod_lt (4*M) hn
    unfold D
    omega
  have count : 3 * (M / D) ≤ n := by
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self M D)).trans bottom
  obtain ⟨size,A,out,room,sub,nd,ok,unique,cap,mass⟩ := all D pos
  refine ⟨size,A,out,room,sub,nd,ok,unique,fun z =>
    (Nat.mul_le_mul_left n (cap z)).trans (Nat.mul_div_le (4*M) n),?_⟩
  have factor : 3 * (C * (n + 2 * (M / D))) ≤ 3 * (n * L) := calc
    _ = C * (3 * (n + 2 * (M / D))) := by ring
    _ ≤ C * (5*n) := Nat.mul_le_mul_left _ (by omega)
    _ = 5*C*n := by ring
    _ ≤ 3*L*n := Nat.mul_le_mul_right _ cost
    _ = _ := by ring
  apply Nat.le_of_mul_le_mul_left _ hn
  rw [← Nat.mul_assoc n L]
  exact mass.trans (Nat.mul_le_mul_right _
    (Nat.le_of_mul_le_mul_left factor (by decide : 0 < 3)))

theorem seven (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 7)
    (hn : 0 < n) (dense : n ≤ ∑ i, (rows i).length) :
    UpperDegree rows 7 200 :=
  upper_degree hn dense (fun _ => seven_budget ss free) (by decide)

theorem eight (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 8)
    (hn : 0 < n) (dense : n ≤ ∑ i, (rows i).length) :
    UpperDegree rows 8 409600 :=
  upper_degree hn dense (fun _ => eight_budget ss free) (by decide)

end OnlineReachabilityPreservers.TerminalCut
