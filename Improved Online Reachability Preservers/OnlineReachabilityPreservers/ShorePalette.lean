import OnlineReachabilityPreservers.LastArcDepth

/-! Choose one of three residues at each distance scale. Two positions
separated by at least one and less than two scale units cannot both
agree with the chosen residue at that scale. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Shore
open Finset
variable {K : Type} [Fintype K] [DecidableEq K] {n p b : ℕ}

def tint (u d : ℕ) : Fin 3 := ⟨(u/d)%3,Nat.mod_lt _ (by decide)⟩

theorem different {u v d : ℕ} (pos : 0 < d) (low : u+d ≤ v) (high : v < u+2*d) :
    tint u d ≠ tint v d := by
  have one : u/d+1 ≤ v/d := by
    simpa [Nat.add_div_right _ pos] using Nat.div_le_div_right (c:=d) low
  have two : v/d ≤ u/d+2 := by
    rw [two_mul,← Nat.add_assoc] at high
    simpa [Nat.add_div_right _ pos] using Nat.div_le_div_right (c:=d) high.le
  intro e
  have h : u/d%3 = v/d%3 := congrArg Fin.val e
  omega

theorem hit (S : Finset K) (goal : K → Fin 3) (few : S.card ≤ b) :
    Fintype.card (K → Fin 3) ≤
      3^b * ∑ f : K → Fin 3, if ∀ k ∈ S, f k = goal k then 1 else 0 := by
  classical
  let e := Equiv.addRight goal
  have eq : (∑ f : K → Fin 3, if ∀ k ∈ S, f k = goal k then 1 else 0 : ℕ) =
      ∑ f : K → Fin 3, if ∀ k ∈ S, f k = ⟨0,by decide⟩ then 1 else 0 := by
    rw [← Equiv.sum_comp e]
    simp [e,Pi.add_apply,show (⟨0,by decide⟩ : Fin 3) = 0 from rfl]
  rw [eq,← IncidenceSample.fiber (by decide : 0 < 3) S]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) few)

theorem choose_tints (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (scope : Fin p → Fin n → Finset K) (goal : Fin p → Fin n → K → Fin 3)
    (few : ∀ i, ∀ x ∈ rows i, (scope i x).card ≤ b) :
    ∃ (f : K → Fin 3) (out : Fin p → List (Fin n)), (∀ i, (out i).Sublist (rows i)) ∧
      (∑ i, (rows i).length) ≤ 3^b * ∑ i, (out i).length ∧
      ∀ i, ∀ x ∈ out i, ∀ k ∈ scope i x, f k = goal i x k := by
  classical
  let good (f : K → Fin 3) (i : Fin p) (x : Fin n) := ∀ k ∈ scope i x, f k = goal i x k
  let out (f : K → Fin 3) (i) := (rows i).filter fun x => decide (good f i x)
  have incl f i : (out f i).Sublist (rows i) := List.filter_sublist
  have per (i : Fin p) : (rows i).length * Fintype.card (K → Fin 3) ≤
      3^b * ∑ f : K → Fin 3, (out f i).length := by
    have eq (f) : (out f i).length =
        ∑ x ∈ (rows i).toFinset, if good f i x then 1 else 0 := by
      rw [← List.toFinset_card_of_nodup ((incl f i).nodup (ss i)),← card_filter]
      congr 1
      ext x
      simp [out]
    simp_rw [eq]
    rw [sum_comm,mul_sum,← List.toFinset_card_of_nodup (ss i),← smul_eq_mul,← sum_const]
    exact sum_le_sum fun x h => hit _ _ (few i x (List.mem_toFinset.mp h))
  have total := sum_le_sum (s:=univ) fun i _ => per i
  rw [← sum_mul,← mul_sum,sum_comm] at total
  have somePick : ∃ f, (∑ i, (rows i).length) ≤ 3^b * ∑ i, (out f i).length := by
    by_contra! bad
    have lt := sum_lt_sum_of_nonempty (univ_nonempty (α := K → Fin 3)) fun f _ => bad f
    rw [← mul_sum,sum_const,card_univ,smul_eq_mul,mul_comm (Fintype.card _)] at lt
    exact lt.not_ge total
  obtain ⟨f,share⟩ := somePick
  refine ⟨f,out f,incl f,share,?_⟩
  exact fun i x h => of_decide_eq_true (List.mem_filter.mp h).2

end OnlineReachabilityPreservers.Shore
