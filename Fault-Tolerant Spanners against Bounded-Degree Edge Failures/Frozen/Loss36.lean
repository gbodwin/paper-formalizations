prelude
import Menu36
namespace Flow36
open JointCover Host Fabric Tickets Rounding Appendix
variable {A V E : Type} [DecidableEq V] [DecidableEq E]
  {ends : A → V × V} {phys : E → V × V} {xs : List A} {D R : A → Nat}
  {G : List E} {c B M L : Nat} {F : A → Table V E}

/-- Missing amount in numerator units, expressed without truncated subtraction. -/
def Gap (xs : List A) (D R : A → Nat) (B : Nat) :=
  100 * (mass xs D * B) ≤ 100 * mass xs R + B

theorem from_relative (hm : 0 < M) (size : mass xs D ≤ M)
    (rel : (100*M-1)*(mass xs D*B) ≤ 100*M*mass xs R) : Gap xs D R B := by
  have hs := Nat.mul_le_mul_right B size
  have hh : 1 ≤ 100*M := by omega
  rw [Nat.sub_mul,Nat.one_mul] at rel
  apply Nat.le_of_mul_le_mul_left _ hm
  rw [Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc M 100,Nat.mul_comm M 100]
  omega

variable (h : Data ends phys xs D G L c B R F) (gap : Gap xs D R B)
include h gap

theorem shortfall :
    100 * mass xs (loss (menu ends R F) D B) ≤ B := by
  have eq : mass xs R + mass xs (loss (menu ends R F) D B) = mass xs D * B := by
    rw [← mplus,← mscale]
    apply list_congr
    intro a ha
    rw [loss,menu,count (h.flow a ha)]
    exact Nat.add_sub_of_le (h.limit a ha)
  unfold Gap at gap
  omega

theorem filled (a : A) (ha : a ∈ xs) : 0 < (menu ends R F a).length := by
  have hn := Nat.le_trans (Nat.mul_le_mul_left 100
    (summand ha (loss (menu ends R F) D B))) (shortfall h gap)
  have ht := Nat.le_mul_of_pos_left B (h.active a ha)
  have hb := h.denom
  unfold loss at hn
  omega


/-- An arbitrary finite ensemble with the correct one-tag marginals. This
also applies directly to the product law, regardless of alphabet sizes. -/
theorem estimate {Z : Type} (U : List Z) (e : E) (he : e ∈ G)
    (v : A → Z → Nat)
    (mean : ∀ a ∈ xs,
      mass U (v a) * (menu ends R F a).length =
        mass (menu ends R F a) (useAt e) * U.length)
    (one : ∀ a ∈ xs, ∀ i ∈ U, v a i ≤ 1) :
    100 * mass xs (fun a => D a * mass U (v a)) ≤ (100*c+1)*U.length := by
  let p := menu ends R F
  have per : ∀ a ∈ xs, D a * mass U (v a) * B ≤
      (mass (p a) (useAt e) + loss p D B a) * U.length := by
    intro a ha
    have hu : mass U (v a) ≤ U.length :=
      Nat.le_trans (mono (z := fun _ => 1) (one a ha)) (by simp [mconst])
    have hs : (p a).length + loss p D B a = D a * B := by
      apply Nat.add_sub_of_le
      unfold p menu
      rw [count (h.flow a ha)]
      exact h.limit a ha
    rw [Nat.mul_comm (D a),Nat.mul_assoc,← hs,Nat.mul_add,mean a ha,Nat.add_mul]
    rw [Nat.mul_comm (mass U (v a))]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hu) _
  have hu := mono per
  rw [mscale,mscale,mplus] at hu
  apply Nat.le_of_mul_le_mul_right _ h.denom
  rw [Nat.mul_assoc 100]
  apply Nat.le_trans (Nat.mul_le_mul_left _ hu)
  rw [← Nat.mul_assoc 100,Nat.mul_add]
  have hc := Nat.add_le_add (Nat.mul_le_mul_left 100 (budget h e he)) (shortfall h gap)
  apply Nat.le_trans (Nat.mul_le_mul_right _ hc)
  exact Nat.le_of_eq (by rw [Nat.add_mul (100*c) 1,Nat.one_mul];simp only [Nat.add_mul];ac_rfl)

variable [DecidableEq A]
theorem fraction (hc : 0 < c) :
    Fractional (fun z => ends z.1) phys (jobs xs D) G L c
      (seeds xs (menu ends R F)) choose := by
  let p := menu ends R F
  let S := seeds xs p
  refine ⟨pos [] (filled h gap),?_,?_,?_⟩
  · intro z hz i hi
    have ha := (tagged.mp hz).1
    exact (Flow36.legal (h.flow _ ha) (h.height _ ha) (Tickets.legal hi _ ha)).1
  · intro z hz i hi
    have ha := (tagged.mp hz).1
    exact (Flow36.legal (h.flow _ ha) (h.height _ ha) (Tickets.legal hi _ ha)).2
  · intro e he
    have hw : 100 * Appendix.bill xs p D e ≤ (100*c+1)*S.length := by
      rw [account]
      exact estimate h gap S e he (fun a i => useAt e (i a))
        (fun _ ha => marginal [] p ha (useAt e)) (fun _ ha _ hi =>
        oneHit (Flow36.legal (h.flow _ ha) (h.height _ ha) (Tickets.legal hi _ ha)).2 e)
    change 99 * Appendix.bill xs p D e ≤ 100*c*S.length
    have hu := Nat.le_mul_of_pos_left S.length hc
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at hw
    rw [Nat.mul_assoc]
    omega
end Flow36
