import Mirror.Counts
noncomputable section
namespace PolynomialVFT.Mirror
open Finset Module Polynomial Generate.Field FieldDomain
variable {p r s n d q : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
variable (b : Basis (Fin (r+1)) (ZMod p) K)

omit [Fact p.Prime] in
theorem offset (hp : 2*s < p) (hs : 0 < s) {i : ℕ} (hi : i < spanSize p r s) :
    pad p s (spanSize p r s+i) / p^(r+1) = 1 := by
  rw [pad_div hp hs,add_comm,Nat.add_div_right _ (by omega),Nat.div_eq_of_lt hi,zero_add]

theorem linear (hp : 2*s < p) (hs : 0 < s) {i : ℕ} (hi : i < spanSize p r s) (a : K) :
    raw b s (d+1) a (spanSize p r s+i) =
      a*labels b 1 + labels b (pad p s (spanSize p r s+i)) := by
  simp only [raw,fieldHash,block,code,offset hp hs hi,message,eval_finsetSum,
    eval_monomial,Function.comp_apply]
  rw [Fin.sum_univ_succ]
  have h1 : 1 < p^(r+1) := one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega)
  simp [digits,Nat.div_eq_of_lt h1,Drop.digit0,Drop.label_zero]

theorem distinct (hp : 2*s < p) (hs : 0 < s) (hq : p^(r+1) < 2*q) (hd : 1 ≤ d)
    (hb : 2 ≤ spanSize p r s) (hn : spanSize p r s+1 < n) :
    Function.Injective (fun a : K => fun x : Fin n => result b q s d a x.val) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  intro a z h
  let L := spanSize p r s
  have : Fact (1 < p^(r+1)) := ⟨one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega)⟩
  have hl : labels b 1 ≠ 0 := by
    rw [← Drop.label_zero b]
    exact (labels b).injective.ne one_ne_zero
  by_contra hne
  have ha (i : ℕ) (hi : i < 2) :
      a*labels b 1 + labels b (pad p s (L+i)) =
      -(z*labels b 1 + labels b (pad p s (L+i))) := by
    have hu := pair b (by omega) hq
      (show result b q s (k+1) a (L+i) = result b q s (k+1) z (L+i) from
        congrFun h ⟨L+i,by unfold L; omega⟩)
    rw [linear b hp hs (hi.trans_le hb),linear b hp hs (hi.trans_le hb)] at hu
    exact hu.resolve_left (fun he => hne (mul_right_cancel₀ hl (add_right_cancel he)))
  have h2 : (2:K) ≠ 0 := by
    have hh : (2 : ZMod p) ≠ 0 := by
      simpa using (show (↑(2:ℕ) : ZMod p) ≠ 0 by
        intro h0
        have ht := congrArg ZMod.val h0
        rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_zero] at ht
        omega)
    simpa only [map_ofNat,map_zero] using (FaithfulSMul.algebraMap_injective (ZMod p) K).ne hh
  have he : labels b (pad p s (L+0)) = labels b (pad p s (L+1)) := by
    apply mul_left_cancel₀ h2
    linear_combination ha 0 (by decide) - ha 1 (by decide)
  have hh := (labels b).injective he
  have hm := congrArg ZMod.val hh
  rw [ZMod.val_natCast,ZMod.val_natCast] at hm
  have ha0 := offset hp hs (show 0 < spanSize p r s by omega)
  have ha1 := offset hp hs (show 1 < spanSize p r s by omega)
  have ht : pad p s (L+0) = pad p s (L+1) := by
    rw [← Nat.div_add_mod (pad p s (L+0)) (p^(r+1)),← Nat.div_add_mod (pad p s (L+1)) (p^(r+1)),hm]
    rw [show pad p s (L+0) / p^(r+1) = 1 from ha0,show pad p s (L+1) / p^(r+1) = 1 from ha1]
  have := pad_inj hp hs ht
  omega

end PolynomialVFT.Mirror
