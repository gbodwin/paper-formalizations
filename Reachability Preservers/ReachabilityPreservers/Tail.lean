import ReachabilityPreservers.Rounds
namespace ReachabilityPreservers.Thin
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] [Fintype V] {G H P : Graph V}
  {w : Level V} {j b : ℕ}

def overload (u : ℕ) (L : Multiset (Graph V)) := (L.filter (fun A => u < A.card)).card

omit [LinearOrder V] [Fintype V] in
theorem split_mass {α : Type*} (u : ℕ) (S : Finset α) (B : α → Multiset (Graph V)) :
    overload u (S.val.bind B) = ∑ x ∈ S, overload u (B x) := by
  rw [overload,Multiset.filter_bind,Multiset.card_bind,sum_eq_multiset_sum]
  rfl

omit [LinearOrder V] [Fintype V] in
theorem below {u : ℕ} {A : Graph V} (m : A.card ≤ u) (n : ℕ) :
    overload u (Multiset.replicate n A) = 0 := by
  apply Multiset.card_eq_zero.mpr
  apply Multiset.filter_eq_nil.mpr
  intro X h
  rw [(Multiset.mem_replicate.mp h).2]
  exact m.not_gt

theorem chance (k r f : ℕ) (opt : Preserves G H P) (a : State G H b j w)
    (time : G.card*b < j+f) :
    2^r * overload ((b+1)*r*H.card) (law G P k b r j f w) ≤
      f * (P.card*2^k) * total b r j f := by
  induction f generalizing j w with
  | zero =>
    have t := a.limit.trans (Nat.mul_le_mul_right b (card_le_card opt.1))
    omega
  | succ f ih =>
    let R := space G w b j r
    let u := (b+1)*r*H.card
    let N := total b r (j+1) f
    let B := P.card*2^k
    rw [law,split_mass,mul_sum]
    calc
      _ ≤ ∑ x ∈ R, ((if bad G P w k b x then 2^r*N else 0) + f*B*N) := by
        apply sum_le_sum
        intro x hx
        have h := inspect_spec (k := k) a opt hx
        split
        next A eq =>
          rw [eq] at h
          rcases h.2 with l|l
          · rw [below l]; simp
          rw [ite_eq_left l]
          have z := Multiset.card_le_card (Multiset.filter_le
            (fun D : Graph V => u < D.card) (Multiset.replicate N A))
          rw [Multiset.card_replicate] at z
          exact (Nat.mul_le_mul_left _ z).trans (Nat.le_add_right _ _)
        next C eq =>
          rw [eq] at h
          exact (ih h (by omega)).trans (Nat.le_add_left _ _)
      _ = 2^r * (R.filter (bad G P w k b)).card * N + R.card * (f*B*N) := by
        rw [sum_add_distrib,← sum_filter,sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul]
        ring
      _ ≤ B * R.card * N + R.card * (f*B*N) :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ (bad_count a P k r)) _
      _ = _ := by
        rw [total,← space_card a]
        change _ = (f+1)*B*(R.card*N)
        ring
end ReachabilityPreservers.Thin
