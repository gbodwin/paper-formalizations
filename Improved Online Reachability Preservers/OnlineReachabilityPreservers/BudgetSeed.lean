import OnlineReachabilityPreservers.BudgetRay

/-! The all-size lattice construction supplies a lower bound at both
orientations of each aspect ratio. Compare this with the growth account. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.BudgetGrid
open Finset
variable {k a b d l t : ℕ}

theorem seed (half : Bool) (k : ℕ) (origin : a = 0 ∨ b = 0)
    (diff : a+b=d) (size : 2*d+6*t ≤ l) (high : 3 ≤ t) :
    ∃ paths : Fin (2^(b+l)) → List (Fin (2^(a+l))),
      (∀ i, (paths i).Nodup) ∧ localOrderAdmissible half k paths ∧
      2^(d+l+t) ≤ 8*∑ i, (paths i).length := by
  let n := 2^(a+l)
  let p := 2^(b+l)
  have eq : max n p = 2^(d+l) := by
    unfold n p
    rcases origin with rfl|rfl
    · exact max_eq_right (Nat.pow_le_pow_right (by decide) (by omega)) |>.trans (by rw [show b=d by omega])
    exact max_eq_left (Nat.pow_le_pow_right (by decide) (by omega)) |>.trans (by rw [show a=d by omega])
  have tall : 8*max n p ≤ 2^(d+l+t) := by
    rw [eq,pow_add 2 (d+l) t,mul_comm 8]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<2) high)
  have volume : (2^(d+l+t))^6 ≤ 512*(n*p)^3*max n p := by
    rw [eq]
    unfold n p
    rw [← pow_mul,← pow_add,← pow_mul,show (512:ℕ)=2^9 by decide,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨v,hv,q,hq,rows,_,valid,free,low,_,_⟩ :=
    exists_frozen_full_all_of_symmetric_density (n:=n) (p:=p)
      (by unfold n; positivity) (by unfold p; positivity)
      ((Nat.mul_le_mul_left 8 (le_max_left ..)).trans tall)
      ((Nat.mul_le_mul_left 8 (le_max_right ..)).trans tall) volume
  have legal : localOrderAdmissible half k rows := by
    have full : BridgeFree (SourceAudit.BeforeIn rows) k := fun j _ => free j
    cases half
    · exact full
    · exact full.halfFree
  obtain ⟨out,ss,ok,total⟩ := exists_disjoint_copies_with_budgets (t:=1) rows
    (fun i => (valid i).2) legal (by simpa using hv : 1*v ≤ n) (by simpa using hq : 1*q ≤ p)
  rw [one_mul] at total
  exact ⟨out,ss,ok,by rwa [total]⟩

/-- For each fixed aspect ratio the lower density is at least 3/19.
The finite inequality allows the aspect ratio to vary with the ceiling. -/
theorem frequency (half : Bool) (two : 2 ≤ k) (origin : a = 0 ∨ b = 0) (l : ℕ) :
    15*l ≤ 656+32*(a+b)+95*(ray half k a b l).card := by
  let d := a+b
  by_cases small : l < 2*d+18
  · omega
  let t := (l-2*d)/6
  have ht : 3 ≤ t := by unfold t; omega
  obtain ⟨paths,ss,ok,low⟩ := seed half k origin (show a+b=d from rfl)
    (by unfold t; omega : 2*d+6*t ≤ l) ht
  have high := account half two a b l paths ss ok
  have ex : 2^((d+l+t)*96) ≤ 2^(3*96+(96*(3+a+b)+97*l+95*(ray half k a b l).card)) := by
    rw [pow_mul,pow_add 2 (3*96),pow_mul 2 3]
    apply (Nat.pow_le_pow_left low 96).trans
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ high
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ex
  unfold t d at this
  omega

end OnlineReachabilityPreservers.BudgetGrid
