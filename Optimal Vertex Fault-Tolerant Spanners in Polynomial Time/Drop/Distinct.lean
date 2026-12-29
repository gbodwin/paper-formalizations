import Drop.Coordinates

noncomputable section
namespace PolynomialVFT.Drop
open Module Finset Polynomial Generate Generate.Field FieldDomain
variable {p r d n : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
variable (b : Basis (Fin (r+1)) (ZMod p) K)

theorem digit0 (q : ℕ) (k : ℕ) (i : Fin k) : digits q k 0 i = 0 := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.cases <;> simp [digits,ih]

theorem linear (a : K) (u : ℕ) (hu : u < p^(r+1)) :
    raw b (d+1) a (u*p^r) = a * labels b u := by
  have h0 : (dataAt b (d+1) (u*p^r)).2 = 0 := by
    change labels b (↑(p*(u*p^r))) = 0
    rw [show p*(u*p^r) = u*p^(r+1) by rw [pow_succ'];ring,
      Nat.cast_mul,ZMod.natCast_self,mul_zero,label_zero]
  simp only [raw,fieldHash,h0,high,Nat.mul_div_cancel _ (NeZero.pos _),message,eval_finsetSum,
    eval_monomial,Function.comp_apply]
  rw [Fin.sum_univ_succ]
  simp [digits,Nat.div_eq_of_lt hu,digit0,label_zero]

theorem separate (hr : 0 < r) (hd : 1 ≤ d)
    (hn : p^(r+1)*p^r ≤ n) :
    Function.Injective (fun a : K => fun x : Fin n => view b d a x.val) := by
  intro a z he
  by_contra h
  have hnz := sub_ne_zero.mpr h
  let i : Fin r := ⟨0,hr⟩
  let w := b.equivFun.symm (fun _ => (1 : ZMod p))
  let c := (labels b).symm (w/(a-z))
  have hx : c.val*p^r < n := (Nat.mul_lt_mul_of_pos_right c.val_lt (NeZero.pos _)).trans_le hn
  have ha : project b (raw b d a (c.val*p^r)) = project b (raw b d z (c.val*p^r)) :=
    congrFun he ⟨_,hx⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  rw [linear b a _ c.val_lt,linear b z _ c.val_lt,ZMod.natCast_zmod_val] at ha
  have h0 : project b ((a-z)*labels b c) = 0 := by
    rw [sub_mul]
    funext j
    simpa [project] using sub_eq_zero.mpr (congrFun ha j)
  have hw : labels b c = w/(a-z) := (labels b).apply_symm_apply _
  rw [hw,mul_div_cancel₀ _ hnz] at h0
  have hv : (1 : ZMod p) = 0 := by simpa [project,w] using congrFun h0 i
  exact one_ne_zero hv

end PolynomialVFT.Drop
