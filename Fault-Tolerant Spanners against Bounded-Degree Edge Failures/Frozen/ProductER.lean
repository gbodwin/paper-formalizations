prelude
import Couple
namespace PairLaw
open LocalGraph JointCover Rounding Fabric Coins Lottery
variable {A : Type} [DecidableEq A] {n N P Q b : Nat}

theorem project {l : List Seed} {r : List Bool} {g : Seed → Bool} {c : Nat}
    (h : Marginal l g c r) (hc : 0 < c) (xs : List A) (ok : (A → Bool) → Prop) :
    safe (draw (false,false) l xs) (fun f => ok (fun x => g (f x))) N ↔
    safe (draw false r xs) ok N := by
  have he := product h xs (fun _ => 1)
  simp only [mconst,Nat.mul_one] at he
  have hp := Nat.pow_pos (n:=xs.length) hc
  unfold safe Sample.count
  rw [he,product h xs (fun f => Sample.bit (¬ ok f)),Nat.mul_assoc]
  exact and_congr ⟨fun hh => Nat.pos_of_mul_pos_left hh, Nat.mul_pos hp⟩
    ⟨fun hh => Nat.le_of_mul_le_mul_left hh hp,Nat.mul_le_mul_left _⟩

theorem combine (s : Span b P Q) (hn : 2 ≤ N) {ok result : State n → Prop}
    (h : safe (samples n b) ok (N^6))
    (extend : ∀ f g, ok f → ok g → result (fun x => f x || g x)) :
    safe (ER n P Q) result (N^5) := by
  obtain ⟨a,d,e⟩ := marginals s
  have hp := Nat.lt_of_lt_of_le s.p s.q
  have h₁ := (project a hp (allPairs n) ok).mpr h
  have h₂ := (project d hp (allPairs n) ok).mpr h
  apply (project e s.bp (allPairs n) result).mp
  refine ⟨h₁.1,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 2)
  rw [Nat.mul_assoc,Nat.mul_two (List.length _)]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hn))
  rw [← Nat.pow_succ]
  apply Nat.le_trans _ (Nat.add_le_add h₁.2 h₂.2)
  rw [← Nat.add_mul]
  apply Nat.mul_le_mul_right
  unfold Sample.count
  rw [← mplus]
  apply mono
  intro f _
  by_cases hl : ok (fun e => (f e).1)
  · by_cases hr : ok (fun e => (f e).2)
    · simp [mix,extend _ _ hl hr]
    · simp [hr,Sample.bit];split <;> omega
  · simp [hl,Sample.bit];split <;> omega
end PairLaw
