import PolynomialVFT.Selection
noncomputable section
namespace PolynomialVFT.Range52
open Separate Finset
attribute [local instance] Classical.propDecidable
variable {V I : Type} [Fintype V] [Fintype I] [Nonempty I] {q D : ℕ} [NeZero q]

/-- Preserve multiplicities by giving every sampled function its own output
permutation. Two cyclic shifts on disjoint intervals suffice. -/
theorem compress (rank : V ≃ Fin (Fintype.card V)) (hq : 64 ≤ q)
    (hn : q ≤ Fintype.card V) (hvol : Fintype.card V ≤ q^D) (hd : 512 ≤ D)
    (hs : q ≤ D^3) (h : I → V → ZMod q) (hl : Local rank h)
    (hg : Good h 1) (g : I → ZMod q)
    (hf : ∀ i x, (rank x).val < q → h i x = g i + ((rank x).val : ZMod q))
    (ha : ∀ i, Base rank 1 (h i)) : Supply rank q D (12*q) := by
  have hgood : ∀ x y, x ≠ y → q * count (fun i => h i x = h i y) ≤ 2*Fintype.card I := by
    simpa only [Good,one_mul] using hg
  obtain ⟨r,hr⟩ := select h (NeZero.pos q) hs hd hvol hgood
  have : NeZero (q/2) := ⟨by omega⟩
  have hm : 2*(q/2) ≤ q := by omega
  have hc : 12*q ≤ (q/2)^2 := by nlinarith [show 32 ≤ q/2 by omega,show q ≤ 2*(q/2)+1 by omega]
  let w := digitCode (NeZero.pos (q/2)) hc
  let H := rekey w (h ∘ r) (g ∘ r)
  have he (i) (x y : V) : H i x = H i y ↔ h (r i) x = h (r i) y :=
    (rotate_inj hm (w i)).eq_iff.trans (sub_left_inj)
  have hv : Local rank H := fun i x y heq hu => hl _ x y heq ((he i x y).mp hu)
  refine ⟨Fin (12*q),_,H,by rw [Fintype.card_fin];omega,le_of_eq (Fintype.card_fin _),?_,?_,?_,
    fun i => Or.inl (rekey_quick rank w (h ∘ r) (g ∘ r) i (by omega) (by decide) (ha _))⟩
  · intro i j hij
    apply w.injective
    apply rotate_distinct hm
    funext z
    let x := rank.symm ⟨z.val,z.val_lt.trans_le hn⟩
    have hx : (rank x).val = z.val := by simp [x]
    have ht : (rank x).val < q := hx ▸ z.val_lt
    have hz := congrFun hij x
    simp only [H,rekey,Function.comp_apply,hf _ x ht,hx,ZMod.natCast_zmod_val,
      add_sub_cancel_left] at hz
    exact hz
  · intro x y hx
    rw [count_congr (fun i => he i x y),Fintype.card_fin]
    exact (Nat.mul_le_mul_left _ (hr x y hx).le).trans (le_of_eq (by ring))
  · intro i y
    refine (Nat.mul_le_mul_left _ (local_bound hv i y)).trans ?_
    nlinarith only [Nat.mul_div_le (Fintype.card V) q,hn,Nat.zero_le (Fintype.card V)]

theorem large (rank : V ≃ Fin (Fintype.card V)) (hq : 64 ≤ q)
    (hn : q ≤ Fintype.card V) (hvol : Fintype.card V ≤ q^D) (hd : 512 ≤ D)
    (hs : q ≤ D^3) : Supply rank q D (12*q) := by
  have hL : 1 ≤ depth V := by unfold depth; omega
  have ht : 1 ≤ stages (depth V) := by unfold stages; omega
  obtain ⟨p,hp,hp0,hp1,_⟩ := prime_choice (4*q*1*depth V) (by positivity)
  obtain ⟨r,hr,hr0,hr1,_⟩ := prime_choice (8*q*1*stages (depth V)) (by positivity)
  have : Fact p.Prime := ⟨hp⟩
  have : Fact r.Prime := ⟨hr⟩
  have hm : Fintype.card V/q+1 ≤ p^depth V :=
    ((Nat.succ_le_succ (Nat.div_le_self _ _)).trans
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)).trans (Nat.pow_le_pow_left hp.two_le _)
  have hu := stage_room hr.two_le (show p ≤ 8*q*1*depth V by nlinarith only [hp1])
    ((Nat.le_mul_of_pos_right _ ht).trans hr0.le)
  let g := residueCode (NeZero.pos r) hu
  let c := digitCode (NeZero.pos p) hm
  let h := deltaHash (q := q) rank g c
  let z : Groups V q := ⟨0,Nat.zero_lt_succ _⟩
  apply compress rank hq hn hvol hd hs h _ (delta_collision rank g c hp0.le hr0.le ht)
    (fun i => twoLevel g q c i z)
  · intro i x hx
    have he : (blocks rank q x).1 = z := Fin.ext (Nat.div_eq_of_lt hx)
    unfold h deltaHash
    rw [he]
    rfl
  · intro j
    refine ⟨.poly p r j.1.val j.2.1.val j.2.2.1.val j.2.2.2.val,
      ⟨by nlinarith only [hp1,Nat.zero_le (q*depth V)],
       by nlinarith only [hr1,Nat.zero_le (q*stages (depth V))],
       j.1.val_lt,j.2.1.val_lt,j.2.2.1.val_lt,j.2.2.2.val_lt⟩,fun x => ?_⟩
    rw [Kernel.run,realize rank hm hu j x,ZMod.natCast_zmod_val]
  · intro i x y he hh
    have he' : (blocks rank q x).1 = (blocks rank q y).1 := Fin.ext he
    unfold h deltaHash at hh
    rw [he'] at hh
    exact low_eq rank he (add_left_cancel hh)
end PolynomialVFT.Range52
