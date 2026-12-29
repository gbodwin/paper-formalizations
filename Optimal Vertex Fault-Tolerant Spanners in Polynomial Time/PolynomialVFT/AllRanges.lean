import PolynomialVFT.SelectedFamily
noncomputable section
namespace PolynomialVFT.Range52
open Separate Finset
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] {q D M : ℕ} [NeZero q]

omit [NeZero q] in
theorem weaken {rank : V ≃ Fin (Fintype.card V)} {N : ℕ}
    (h : Supply rank q D M) (hM : M ≤ N) : Supply rank q D N := by
  obtain ⟨I,t,H,a,b,c⟩ := h
  exact ⟨I,t,H,a,b.trans hM,c⟩

theorem simple_case (rank : V ≃ Fin (Fintype.card V)) (hn : q ≤ Fintype.card V)
    (he : Fintype.card V ≤ q ∨ q ≤ D) : Supply rank q D 1 := by
  let h := fun (_ : Unit) (x : V) => ((rank x).val : ZMod q)
  have hl : Local rank h := fun _ _ _ => low_eq rank
  refine ⟨Unit,_,h,Fintype.card_pos,by simp,fun _ _ _ => Subsingleton.elim _ _,?_,?_,
    fun _ => Or.inl (plain (simple rank 1))⟩
  · intro x y hx
    rcases he with he|he
    · have ht (i) : h i x ≠ h i y := fun e => hx (hl i x y (by
        rw [Nat.div_eq_of_lt ((rank x).isLt.trans_le he),
          Nat.div_eq_of_lt ((rank y).isLt.trans_le he)]) e)
      simp [count,ht]
    · exact Nat.mul_le_mul he (card_le_univ _)
  · intro i y
    refine (Nat.mul_le_mul_left _ (local_bound hl i y)).trans ?_
    nlinarith only [Nat.mul_div_le (Fintype.card V) q,hn,Nat.zero_le (Fintype.card V)]

theorem bounded (rank : V ≃ Fin (Fintype.card V)) (hq : 1 < q)
    (hn : q ≤ Fintype.card V) (hD : D = Nat.clog q (Fintype.card V)) :
    Supply rank q D (2^54*q^7*q) := by
  by_cases h : Fintype.card V ≤ q ∨ q ≤ D
  · exact weaken (simple_case rank hn h) (by change 0 < _; positivity)
  push Not at h
  have hd : 1 < D := by rw [hD,Nat.lt_clog_iff_pow_lt hq,pow_one]; exact h.1
  have hL : depth V ≤ q^2 := by
    have ht := Nat.le_pow_clog hq (Fintype.card V)
    rw [← hD] at ht
    have hv : Fintype.card V < 2^(q*q) := by
      rw [pow_mul]
      exact (ht.trans_lt (pow_lt_pow_right₀ hq h.2)).trans_le
        (Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _)
    rw [pow_two]
    exact Nat.log_lt_of_lt_pow (by omega) hv
  obtain ⟨I,t,H,a,b,c,g,e,f⟩ := distinct_family rank (le_refl 1) q
  refine ⟨I,t,H,a,b.trans ?_,c,?_,?_,fun i => Or.inl (f i)⟩
  · unfold limit
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL 2)).trans
    exact le_of_eq (by ring)
  · intro x y hxy
    simpa using (g x y hxy).trans (Nat.mul_le_mul_right _ (show 1+1 ≤ D by omega))
  · intro i y
    refine (Nat.mul_le_mul_left _ (e i y)).trans ?_
    nlinarith only [Nat.mul_div_le (Fintype.card V) q,hn,Nat.zero_le (Fintype.card V)]

omit [NeZero q] in
theorem depth_bound (hq : 1 < q) : Nat.clog q (Fintype.card V) ≤ depth V := by
  apply (Nat.clog_le_iff_le_pow hq).mpr
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le.trans (Nat.pow_le_pow_left hq _)

omit [NeZero q] in
theorem near (rank : V ≃ Fin (Fintype.card V)) (hq : 6 ≤ q) (hn : q < Fintype.card V)
    (hD : D = Nat.clog q (Fintype.card V)) {p : ℕ} (hp : p.Prime)
    (hl : 3*q ≤ 2*p) (hu : p < 2*q) (hg : (2*q-p)*D ≤ 2*q) :
    Supply rank q D (2*q) := by
  have hq' : 1 < q := by omega
  have : Fact p.Prime := ⟨hp⟩
  have hd : 1 < D := by rw [hD,Nat.lt_clog_iff_pow_lt hq',pow_one]; exact hn
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show D ≠ 0 by omega)
  apply folded (p := p) rank hn hq hl hu (by omega)
  · change Fintype.card V ≤ q^d.succ; rw [hD]; exact Nat.le_pow_clog hq' _
  · have hb := depth_bound (V := V) hq'
    omega
  · rw [Nat.sub_mul] at hg
    nlinarith [Nat.sub_le_iff_le_add.mp hg]

omit [NeZero q] in
/-- With no prime-gap input, an internal prime from Bertrand suffices for
the same target alphabet and twice the collision factor. -/
theorem twice (rank : V ≃ Fin (Fintype.card V)) (hq : 4 ≤ q) (hn : q < Fintype.card V)
    (hD : D = Nat.clog q (Fintype.card V)) : Supply rank q (2*D) (2*q) := by
  obtain ⟨p,hp,hp0,hp1⟩ := Nat.exists_prime_lt_and_le_two_mul q (by omega)
  obtain ⟨j,hj⟩ := Nat.Prime.odd_of_ne_two hp (by omega)
  have : Fact p.Prime := ⟨hp⟩
  have hu : p < 2*q := by omega
  have hq' : 1 < q := by omega
  have hl : D ≤ depth V := hD ▸ depth_bound hq'
  have hd : 1 < D := by rw [hD,Nat.lt_clog_iff_pow_lt hq',pow_one]; exact hn
  have hs : q ≤ 2*(p/2) := by omega
  have hvol : Fintype.card V ≤ p^D*(p/2) := by
    rw [hD]
    exact ((Nat.le_pow_clog hq' _).trans (Nat.pow_le_pow_left hp0.le _)).trans
      (Nat.le_mul_of_pos_right _ (by omega))
  let h := hashes (n := Fintype.card V) (p := p) q (p/2) D
  refine ⟨ZMod p,_,fun a => h a ∘ rank,Fintype.card_pos,by rw [ZMod.card];omega,?_,?_,?_,
    fun i => Or.inr ⟨p,i.val,D,hu,i.val_lt,hl,fun x => realized hu i (rank x) D⟩⟩
  · intro a b hab
    apply unique (s := p/2) (n := Fintype.card V) (p := p) (q := q) (by omega) hu (by omega) hd.le (by omega)
    funext z
    simpa [h] using congrFun hab (rank.symm z)
  · intro x y hxy
    rw [ZMod.card,mul_comm (2*D)]
    exact Nat.mul_le_mul hp0.le (collision (p := p) (by omega) (by omega) hu hvol
      _ _ (rank.injective.ne hxy))
  · intro a y
    have hv : count (fun x => (h a ∘ rank) x = y) ≤ count (fun z => h a z = y) := by
      rw [count_def,count_def]
      apply card_le_card_of_injOn rank
      · exact fun _ hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
      · exact rank.injective.injOn
    refine (Nat.mul_le_mul_left q (hv.trans (fiber (p := p) (by omega) (by omega) hu D a y))).trans ?_
    nlinarith only [Nat.mul_le_mul_right (Fintype.card V/(p/2)) hs,
      Nat.mul_div_le (Fintype.card V) (p/2),hn]
end PolynomialVFT.Range52
