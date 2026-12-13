import OnlineReachabilityPreservers.TurnGuard
import OnlineReachabilityPreservers.TerminalNineCases

/-! A sufficient condition on original entrances, before any path is changed.
Only the ranks among the proposed occurrences matter. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.WindowPair.Turn
open Finset Comparison Detour TerminalCut
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p w t k : ℕ} {rows pool : Family n p}

def active (pool : Family n p) (v : Fin n) := univ.filter fun i => v ∈ pool i

def Recent (rows pool : Family n p) (t w : ℕ) :=
  ∀ i, ∀ v ∈ pool i, rank (active pool v) i ≤ score (active pool v) rows v t i + w

theorem gap {x y q : ℕ} (lt : x < y) (same : x % q = y % q) : x+q ≤ y := by
  have a := Nat.mod_add_div x q
  have b := Nat.mod_add_div y q
  have step : x / q + 1 ≤ y / q := by
    by_contra! fail
    have := Nat.mul_le_mul_left q (show y/q ≤ x/q by omega)
    omega
  have more := Nat.mul_le_mul_left q step
  rw [Nat.mul_succ] at more
  omega

theorem choose (nd : ∀ i, (pool i).Nodup) (recent : Recent rows pool t w) :
    ∃ A : Family n p, (∀ i, (A i).Sublist (pool i)) ∧ mass pool ≤ (w+1)*mass A ∧
      ∀ ⦃v i j⦄, v ∈ A i → v ∈ A j → j < i →
        rank (active pool v) j < score (active pool v) rows v t i := by
  let c (i : Fin p) (v : Fin n) : Fin (w+1) :=
    ⟨rank (active pool v) i % (w+1),Nat.mod_lt _ (Nat.succ_pos w)⟩
  let A (d : Fin (w+1)) (i : Fin p) := (pool i).filter fun x => decide (c i x = d)
  have sub (d i) : (A d i).Sublist (pool i) := List.filter_sublist
  have per (i) : (pool i).length = ∑ d, (A d i).length := by
    rw [← List.toFinset_card_of_nodup (nd i),card_eq_sum_card_fiberwise (f := c i)
      (t := univ) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun d _ => ?_
    rw [← List.toFinset_card_of_nodup ((sub d i).nodup (nd i))]
    congr 1
    ext x
    simp [A]
  have all : mass pool = ∑ d, mass (A d) := by
    unfold mass
    rw [sum_comm (s := (univ : Finset (Fin (w+1))))]
    exact sum_congr rfl fun i _ => per i
  obtain ⟨d,_,top⟩ := exists_max_image univ (fun d => mass (A d))
    (show (univ : Finset (Fin (w+1))).Nonempty from ⟨0,mem_univ _⟩)
  refine ⟨A d,sub d,?_,?_⟩
  · rw [all]
    simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using
      sum_le_sum (s := univ) (g := fun _ => mass (A d)) top
  intro v i j hi hj lt
  have same {a} (on : v ∈ A d a) : c a v = d := of_decide_eq_true (List.mem_filter.mp on).2
  have first : j ∈ active pool v := mem_filter.mpr ⟨mem_univ _,(sub d j).subset hj⟩
  have smaller : rank (active pool v) j < rank (active pool v) i :=
    predecessor_count_strict first lt
  have sep := gap (q:=w+1) smaller (congrArg Fin.val ((same hj).trans (same hi).symm))
  have near := recent i v ((sub d i).subset hi)
  omega

theorem core (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) k)
    (sub : ∀ i, (pool i).Sublist (rows i)) (recent : Recent rows pool t w)
    {l : ℕ} (fits : t+l+2 ≤ k) :
    ∃ kept : Family n p, (∀ i, (kept i).Sublist (rows i)) ∧
      mass pool ≤ ((w+1)*(4*(t+1)))*mass kept ∧ NoCycle kept l := by
  obtain ⟨A,left,cost,good⟩ := choose (fun i => (sub i).nodup (ss i)) recent
  obtain ⟨kept,right,pay,cut⟩ :=
    TerminalNine.reserve_on rows A (fun i => (left i).nodup ((sub i).nodup (ss i))) t
  have inside i := (right i).trans ((left i).trans (sub i))
  refine ⟨kept,inside,?_,eliminate ss inside free cut (active pool) ?_ fits⟩
  · rw [mul_assoc]
    exact cost.trans (Nat.mul_le_mul_left _ pay)
  intro v i j hv hq earlier
  exact good ((right i).subset hv) ((right j).subset hq) earlier

end OnlineReachabilityPreservers.WindowPair.Turn
