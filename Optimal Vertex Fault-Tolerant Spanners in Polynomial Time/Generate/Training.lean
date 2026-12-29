import Generate.Distinct
namespace PolynomialVFT.Generate
open Separate

/-- Count trial slots for the two prime searches. -/
def trials (n q B : ℕ) :=
  if n ≤ q ∨ q = 1 then 0 else
    let L := Nat.log 2 n + 1
    (search (4*q*(4*B)*L)).2 + (search (8*q*(4*B)*stages L)).2

/-- Digit i uses i divisions followed by a remainder. Rotations also
evaluate the preliminary kernel at zero. The constant includes the
index split, offsets and a descriptor write. -/
def descriptorCharge (q L : ℕ) : Code → ℕ
  | .plain _ => 1
  | .marked _ _ m _ => 16 + ((List.range m).map (· + 1)).sum
  | .rotated k _ _ m _ =>
    16 + ((List.range m).map (· + 1)).sum + (k.run L (stages L) q 0).2

def perKey (L M : ℕ) := 33 + (Nat.log 2 M + 40)^2 + 10*L

theorem digit_work (m : ℕ) : ((List.range m).map (· + 1)).sum ≤ m^2 := by
  rw [pow_two]
  apply le_trans (List.sum_le_length_nsmul _ m ?_)
  · simp
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mp hi

theorem key_bound {q B M L : ℕ} {c : Code} (hc : c.small L (stages L) q B M) :
    descriptorCharge q L c ≤ perKey L M := by
  cases c with
  | plain => simp only [descriptorCharge,perKey]; omega
  | marked k b m w =>
    have h : m ≤ Nat.log 2 M := hc.2.2.1
    have := (digit_work m).trans (Nat.pow_le_pow_left (h.trans (Nat.le_add_right _ 40)) 2)
    simp only [descriptorCharge,perKey]
    omega
  | rotated k b t m w =>
    have h : m ≤ 40 := hc.2.2.2.2.1
    have := (digit_work m).trans (Nat.pow_le_pow_left (h.trans (Nat.le_add_left _ _)) 2
      : m^2 ≤ (Nat.log 2 M + 40)^2)
    have he := kernel_length L q 0 k
    simp only [descriptorCharge,perKey]
    omega

theorem trial_bound (n q B : ℕ) (hq : 0 < q) (hb : 1 ≤ B) :
    trials n q B ≤ 18944*(B*q*(Nat.log 2 n+1))^2 := by
  unfold trials
  split
  · exact Nat.zero_le _
  let L := Nat.log 2 n + 1
  have hl : 0 < L := Nat.succ_pos _
  have ht : 0 < stages L := by unfold stages; omega
  have hd : stages L ≤ 3*L := by unfold stages; have := Nat.log_le_self 2 L; omega
  let a := 4*q*(4*B)*L
  let b := 8*q*(4*B)*stages L
  have ha : 0 < a := by unfold a; positivity
  have hh : 0 < b := by unfold b; positivity
  have he : b ≤ 96*(B*q*L) := by
    unfold b
    nlinarith only [Nat.mul_le_mul_left (q*B) hd]
  apply (Nat.add_le_add (find_prime a ha.ne').2.2.2 (find_prime b hh.ne').2.2.2).trans
  change 2*a*a + 2*b*b ≤ 18944*(B*q*L)^2
  unfold a
  nlinarith only [Nat.pow_le_pow_left he 2]

variable {V : Type} [Fintype V]

theorem generation_bound (rank : V ≃ Fin (Fintype.card V)) (q B : ℕ) [NeZero q]
    (hb : 1 ≤ B) :
    let n := Fintype.card V
    let L := depth V
    let M := limit q B L
    let a := save (factory n q B)
    trials n q B + (a.toList.map (descriptorCharge q L)).sum ≤
      18944*(B*q*L)^2 + M*perKey L M := by
  intro n L M a
  obtain ⟨I,fi,h,e,_,hm,_,_,_,hh⟩ := made (q:=q) rank hb
  apply Nat.add_le_add (trial_bound n q B (NeZero.pos q) hb)
  apply le_trans (List.sum_le_length_nsmul _ (perKey L M) ?_)
  · simp only [List.length_map,Array.length_toList,smul_eq_mul]
    apply Nat.mul_le_mul_right
    simpa only [a,save,List.size_toArray,List.length_map,List.length_range] using hm
  · intro y hy
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hy
    have hv : c ∈ (List.range (factory n q B).countKeys).map (factory n q B).atKey := by
      simpa only [a,save,List.toList_toArray] using hc
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    obtain ⟨j,hj⟩ := e.surjective ⟨i,List.mem_range.mp hi⟩
    have hk := (hh j).1
    rw [hj] at hk
    exact key_bound hk

end PolynomialVFT.Generate
