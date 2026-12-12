import OnlineReachabilityPreservers.PrismTrade

/-! Real indexed examples outside both earlier power tests. They need
not maximize the size of a half-three family. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Prism
open Finset
local notation "Before" => SourceAudit.BeforeIn

private theorem outside {w H i j : ℕ} (large : 16^20 < w) (lo : w^81 ≤ 8*H)
    (orientation : i = 49 ∧ j = 80 ∨ i = 80 ∧ j = 49) :
    ¬ LiftedPowerRange (w^i) (w^j) H := by
  rintro ⟨h,pos,test⟩
  let D := (h+1)*(h+2)
  let u := 2*h+2
  let v := h*(h+2)
  have gap : D + (i*u)*20 + (j*v)*20 ≤ (81*D)*20 := by
    unfold D u v
    rcases orientation with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · nlinarith [sq_nonneg ((38:ℤ)*h-303)]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    nlinarith
  have positive : 0 < w := by omega
  have bound : (w^81)^D ≤ 16^D*(w^i)^u*(w^j)^v := by
    refine (Nat.pow_le_pow_left lo D).trans ?_
    rw [mul_pow]
    refine (Nat.mul_le_mul_left (8^D) test).trans_eq ?_
    rw [← mul_assoc,← mul_assoc,← mul_pow]
    rfl
  apply (not_lt_of_ge (Nat.pow_le_pow_left bound 20))
  calc
    _ = (16^20)^D * w^((i*u)*20) * w^((j*v)*20) := by
      rw [mul_pow,mul_pow,← pow_mul (16:ℕ),mul_comm D 20,pow_mul (16:ℕ) 20]
      simp only [pow_mul]
    _ < w^D * w^((i*u)*20) * w^((j*v)*20) :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right
        (Nat.pow_lt_pow_left large (by unfold D; positivity)) (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [← pow_add,← pow_add,← pow_mul w 81,← pow_mul]
      exact Nat.pow_le_pow_right positive gap

set_option exponentiation.threshold 900 in
theorem examples (w : ℕ) (large : 16^20 < w) :
    let n := w^49
    let p := w^80
    ∃ paths : Fin p → List (Fin n), (∀ i, (paths i).Nodup) ∧ BridgeFree (Before paths) 3 ∧
      let H := ∑ i, (paths i).length
      w^81 ≤ 8*H ∧ H ≤ w^81 ∧ Test n p H ∧ ¬ DualBox.Range n p H := by
  intro n p
  have pos : 0 < w := by omega
  have hn : 0 < n := pow_pos pos _
  have hp : 0 < p := pow_pos pos _
  have le : n ≤ p := Nat.pow_le_pow_right pos (by decide : 49 ≤ 80)
  have big : 64*p < w^81 := by
    rw [show w^81 = w*p by unfold p; ring]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hp
  have passes {H} (lo : H ≤ w^81) : Test n p H := by
    apply eighth
    · refine (Nat.pow_le_pow_left lo _).trans ?_
      rw [mul_assoc]
      refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by positivity))
      unfold n p
      exact le_of_eq (by ring)
    refine (Nat.pow_le_pow_left lo _).trans ?_
    rw [mul_assoc]
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by positivity))
    unfold n p
    rw [← pow_mul,← pow_mul,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right pos (by decide)
  obtain ⟨v,vn,q,qp,out,_,clean,free,low,_⟩ := frozen hn hp (by omega) (by omega)
    (.inl (passes (le_refl (w^81))))
  obtain ⟨full,ss,ok,top,_,_⟩ := localOrderExtremal_isDense n p 3 false hn hp
  have hi := Weave.Ceiling.smaller top vn qp out (fun i => (clean i).2) free
  let L := min (w^81) (∑ i, (full i).length)
  obtain ⟨paths,nd,legal,total⟩ := full_three_cap_mass (L := L) full ss ok (min_le_right ..)
  refine ⟨paths,nd,legal,?_⟩
  dsimp only
  rw [total]
  have lo : w^81 ≤ 8*L := by unfold L; omega
  refine ⟨lo,min_le_left ..,passes (min_le_left ..),?_⟩
  unfold DualBox.Range
  rw [max_eq_right le]
  rintro (small|symm|forward|back)
  · omega
  · have fail : (8:ℕ)^6 * (512*(n*p)^3*p) < (w^81)^6 := by
      unfold n p
      rw [show (8:ℕ)^6*(512*(w^49*w^80)^3*w^80) = (8^6*512)*w^467 by ring,
        show (w^81)^6 = w^19*w^467 by ring]
      exact Nat.mul_lt_mul_of_pos_right ((by omega : 8^6*512 < w).trans_le
        (Nat.le_self_pow (by decide : 19 ≠ 0) _)) (by positivity)
    exact fail.not_ge ((Nat.pow_le_pow_left lo _).trans
      (by rw [mul_pow]; exact Nat.mul_le_mul_left _ symm))
  · exact outside large lo (.inl ⟨rfl,rfl⟩) forward
  exact outside large lo (.inr ⟨rfl,rfl⟩) back

end OnlineReachabilityPreservers.Prism
