import VeryFaulty.TangentGap
import VeryFaulty.TwoFault
namespace VeryFaulty.Unit
namespace Tangent
open Matching

theorem pack {h m D n : ℕ} (hh : 0 < h) (hm : 0 < m)
    (sz : (D*m^2+1)*h^4 < m^D)
    (budget : 2*((2*m)^D*h)+m^D*((h+1)*(2*h^2*(4*h^3)))+72*((2*m)^D*h)^2 ≤ n) :
    ∃ A : Block, Fintype.card A.V = n ∧ Clean A.E ∧ A.s ≠ A.t ∧
      ∀ H, FT A.E H one {(A.s,A.t)} 2 0 → m^D*h^7 ≤ H.card := by
  classical
  have count : Fintype.card (Group h) = h^4 := by
    simp only [Group,Fintype.card_prod,Fintype.card_fin]; ring
  rw [← count] at sz
  obtain ⟨M⟩ := Matching.build _ sz
  have pos := Nat.mul_pos (Nat.pow_pos (by omega : 0 < 2*m) (n := D)) hh
  have cu : Fintype.card (Label (Box D (2*m)) h) ≤ (2*m)^D*h := by simp [Label,Box]
  obtain ⟨B,_,le,cl,dis,hard⟩ := theorem35_transfer (inner M) (by decide : 0 < 1) _ _ pos pos cu cu
  have fit : Fintype.card B.V ≤ n := by
    apply le.trans
    apply (Nat.add_le_add (Nat.add_le_add le_rfl (overhead_one pos 1)) (overhead_one pos 1)).trans
    apply le_trans _ budget
    simp only [V,Label,Point,Box,Fintype.card_sum,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
    exact le_of_eq (by ring)
  let a := n - Fintype.card B.V
  refine ⟨pad B a,?_,clean_join cl (fun _ _ h => (Finset.notMem_empty _ h).elim),
    fun e => dis (Sum.inl.inj e),?_⟩
  · change Fintype.card (B.V ⊕ Fin a) = n
    rw [Fintype.card_sum,Fintype.card_fin]; unfold a; omega
  intro H h
  have u := (hard _ (restrict_pad B a h)).trans
    (restrict_card (f := Unit.left (Fin a)) Sum.inl_injective)
  rw [show Fintype.card (Box D m) = m^D by simp [Box]] at u
  exact u

variable {t p : ℕ}
theorem enough (ht : 40*p+5 ≤ t) :
    ((40*p+4)*t^2+1)*(t^(10*p))^4 < t^(40*p+4) := by
  have hp : 0 < t := by omega
  calc
    _ ≤ (40*p+5)*t^2 * (t^(10*p))^4 :=
      Nat.mul_le_mul_right _ (by nlinarith [Nat.pow_pos (n := 2) hp])
    _ ≤ t*t^2 * (t^(10*p))^4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ht)
    _ = t^(40*p+3) := by ring
    _ < t^(40*p+4) := Nat.pow_lt_pow_right (by omega) (by omega)

theorem fits (ht : 2^(40*p+4)+100 ≤ t) :
    let h := t^(10*p)
    let D := 40*p+4
    2*((2*t)^D*h)+t^D*((h+1)*(2*h^2*(4*h^3)))+72*((2*t)^D*h)^2 ≤ t^(100*p+11) := by
  dsimp only
  have non : 0 ≤ 2^(40*p+4) := Nat.zero_le _
  have hp : 0 < t := by omega
  have ub : (2*t)^(40*p+4) ≤ t^(40*p+5) := by
    rw [mul_pow]
    exact (Nat.mul_le_mul_right _ (by omega : 2^(40*p+4) ≤ t)).trans (by rw [← pow_succ'])
  have a := Nat.mul_le_mul_right (t^(10*p)) ub
  apply (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ a) le_rfl)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left a _))).trans
  have po (i : ℕ) (hi : i ≤ 100*p+10) : t^i ≤ t^(100*p+10) := Nat.pow_le_pow_right hp hi
  calc
    _ = 2*t^(50*p+5) + 8*t^(100*p+4) + 8*t^(90*p+4) + 72*t^(100*p+10) := by ring
    _ ≤ 90*t^(100*p+10) := by
      have := po (50*p+5) (by omega); have := po (100*p+4) (by omega)
      have := po (90*p+4) (by omega); omega
    _ ≤ t*t^(100*p+10) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by rw [← pow_succ']
end Tangent

/-- Theorem 3.4, with arbitrarily small losses and every large output size. -/
theorem theorem34 (p : ℕ) (hp : 0 < p) :
    ∃ N, ∀ n ≥ N, ∃ A : Block, Fintype.card A.V = n ∧ Clean A.E ∧ A.s ≠ A.t ∧
      ∀ H, FT A.E H one {(A.s,A.t)} 2 0 → n^(11*p-1) ≤ H.card^(10*p) := by
  let u := 2^(40*p+4) + 100 + 4*(100*p+11)
  refine ⟨u^(100*p+11),?_⟩
  have non : 0 ≤ 2^(40*p+4) := Nat.zero_le _
  intro n hn
  obtain ⟨t,ht,lo,hi⟩ := OracleFamily.choose_scale (by omega) (by unfold u; omega) hn
  have a : 40*p+5 ≤ t := by unfold u at ht; omega
  have b : 2^(40*p+4)+100 ≤ t := by unfold u at ht; omega
  have pos : 0 < t := by omega
  obtain ⟨A,sz,cl,dis,hard⟩ := Tangent.pack (Nat.pow_pos pos) pos (Tangent.enough a)
    ((Tangent.fits b).trans lo)
  refine ⟨A,sz,cl,dis,fun H ok => ?_⟩
  have e : t^(110*p+4) ≤ H.card := by
    apply le_trans _ (hard H ok)
    exact le_of_eq (by ring)
  apply (Nat.pow_le_pow_left hi _).trans
  apply le_trans _ (Nat.pow_le_pow_left e _)
  apply powers pos
  have eq : 11*p-1+1 = 11*p := by omega
  nlinarith [congrArg (fun z => (100*p+12)*z) eq]
end VeryFaulty.Unit
