import PolynomialVFT.Regime
noncomputable section
namespace PolynomialVFT
namespace Separate
open Finset
attribute [local instance] Classical.propDecidable
variable {q m B : ℕ} [NeZero q] {I : Type} [Fintype I] {V : Type} [Fintype V]


variable [Nonempty I]
def enumerate (p r : ℕ) [NeZero p] [NeZero r] :
    Keys p r ≃ Fin (Fintype.card (Keys p r)) :=
  let u := (ZMod.finEquiv p).toEquiv.symm
  let v := (ZMod.finEquiv r).toEquiv.symm
  let w := (v.prodCongr v).trans finProdFinEquiv
  let z := (v.prodCongr w).trans finProdFinEquiv
  ((u.prodCongr z).trans finProdFinEquiv).trans (finCongr (by
    simp only [Keys,Seeds,Fintype.card_prod,ZMod.card]))


theorem combine (rank : V ≃ Fin (Fintype.card V)) (hq : 1 < q) (hn : q ≤ Fintype.card V)
    (hb : 1 ≤ B) (idx : I ≃ Fin (Fintype.card I)) (h : I → V → ZMod q)
    (hl : Local rank h) (hg : Good h (4*B))
    (g : I → ZMod q) (hs : ∀ i x, (rank x).val < q → h i x = g i + ((rank x).val : ZMod q))
    (ha : ∀ i, Base rank B (h i))
    (hc : Fintype.card I ≤ size q B (depth V)) :
    Family rank q B (limit q B (depth V)) := by
  have ht : 1 ≤ depth V := by unfold depth; omega
  by_cases hbig : big q B (depth V)
  · have : NeZero (q/40) := ⟨by have := hbig.1; omega⟩
    exact large_range rank hn idx h hl hg g hs (Nat.div_le_self _ 40) (by decide : 40 ≤ 40) ha (Nat.mul_div_le q 40)
      (big_size hbig ht hc) (standard_size ht hb hc)
  · exact small_range rank hq (by omega) hb idx h hl hg ha (small_size ht hb hbig hc)

omit [NeZero q] in
theorem sized {p r L : ℕ} [Fact p.Prime] [Fact r.Prime]
    (hp : p ≤ 8*q*(4*B)*L) (hr : r ≤ 16*q*(4*B)*stages L) :
    Fintype.card (Keys p r) ≤ size q B L := by
  simp only [Keys,Seeds,Fintype.card_prod,ZMod.card]
  rw [show r*(r*r) = r^3 by ring]
  apply le_trans (Nat.mul_le_mul hp (Nat.pow_le_pow_left hr 3))
  unfold size
  exact le_of_eq (by ring)

theorem delta_family (rank : V ≃ Fin (Fintype.card V)) (hq : 1 < q)
    (hn : q ≤ Fintype.card V) (hb : 1 ≤ B)
    {p r : ℕ} [Fact p.Prime] [Fact r.Prime]
    (hp : 4*q*(4*B)*depth V ≤ p) (hp' : p ≤ 8*q*(4*B)*depth V)
    (hr : 8*q*(4*B)*stages (depth V) ≤ r) (hr' : r ≤ 16*q*(4*B)*stages (depth V))
    (idx : Keys p r ≃ Fin (Fintype.card (Keys p r))) :
    Family rank q B (limit q B (depth V)) := by
  have hd : 1 ≤ stages (depth V) := by unfold stages; omega
  have h2 := (Fact.out : p.Prime).two_le
  have h3 := (Fact.out : r.Prime).two_le
  have hm : Fintype.card V/q+1 ≤ p^depth V :=
    ((Nat.succ_le_succ (Nat.div_le_self _ _)).trans
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)).trans (Nat.pow_le_pow_left h2 _)
  have hu := stage_room h3 hp' ((Nat.le_mul_of_pos_right _ hd).trans hr)
  let g := residueCode (NeZero.pos r) hu
  let c := digitCode (NeZero.pos p) hm
  let h := deltaHash (q := q) rank g c
  let z : Groups V q := ⟨0,Nat.zero_lt_succ _⟩
  apply combine rank hq hn hb idx h _ (delta_collision rank g c hp hr hd)
    (fun i => twoLevel g q c i z) _ _ (sized hp' hr')
  · intro i x y he hh
    have he' : (blocks rank q x).1 = (blocks rank q y).1 := Fin.ext he
    unfold h deltaHash at hh
    rw [he'] at hh
    exact low_eq rank he (add_left_cancel hh)
  · intro i x hx
    have he : (blocks rank q x).1 = z := Fin.ext (Nat.div_eq_of_lt hx)
    unfold h deltaHash
    rw [he]
    rfl

  · intro j
    refine ⟨.poly p r j.1.val j.2.1.val j.2.2.1.val j.2.2.2.val,
      ⟨hp',hr',j.1.val_lt,j.2.1.val_lt,j.2.2.1.val_lt,j.2.2.2.val_lt⟩,fun x => ?_⟩
    rw [Kernel.run,realize rank hm hu j x,ZMod.natCast_zmod_val]

theorem distinct_family (rank : V ≃ Fin (Fintype.card V)) (hb : 1 ≤ B) (q : ℕ) [NeZero q] :
    Family rank q B (limit q B (depth V)) := by
  have hL : 1 ≤ depth V := by unfold depth; omega
  have hq := NeZero.pos q
  have hpos : 0 < limit q B (depth V) := by unfold limit; positivity
  by_cases h : Fintype.card V ≤ q
  · exact tiny rank h B hpos
  by_cases he : q = 1
  · subst q
    exact trivial_range _ _ hpos
  have hd : 1 ≤ stages (depth V) := by unfold stages; omega
  obtain ⟨p,hp,hp0,hp1,_⟩ := prime_choice (4*q*(4*B)*depth V) (by positivity)
  obtain ⟨r,hr,hr0,hr1,_⟩ := prime_choice (8*q*(4*B)*stages (depth V)) (by positivity)
  have : Fact p.Prime := ⟨hp⟩
  have : Fact r.Prime := ⟨hr⟩
  exact delta_family rank (by omega) (by omega) hb hp0.le (by nlinarith only [hp1])
    hr0.le (by nlinarith only [hr1]) (enumerate p r)

/-- The structural form of 5.1 with genuinely distinct functions, including
the necessary range correction and simultaneous worst-case balance. -/
theorem distinct51 (rank : V ≃ Fin (Fintype.card V)) (δ : ℝ) (hd : 1 < δ)
    (q : ℕ) [NeZero q] :
    ∃ (J : Type) (_ : Fintype J) (h : J → V → ZMod q),
      0 < Fintype.card J ∧ Fintype.card J ≤ 2^54 * (precision δ)^7 * q^4 * (depth V)^2 ∧
      Function.Injective h ∧
      (∀ x y, x ≠ y → (count (fun i => h i x = h i y) : ℝ)/Fintype.card J ≤ δ/q) ∧
      (∀ i y, count (fun x => h i x = y) ≤ Fintype.card V/q+1) ∧
      (q ≤ Fintype.card V → Balanced h q) ∧
      (∀ i, Quick rank (precision δ) (limit q (precision δ) (depth V)) (h i)) := by
  obtain ⟨J,fj,h,hp,hm,hi,hc,hl,heval⟩ := distinct_family rank (precision_bounds hd).1 q
  refine ⟨J,fj,h,hp,hm,hi,fun x y he => delta_cast (NeZero.pos q) hp
    (precision_bounds hd).1 (precision_bounds hd).2.1 (hc x y he),hl,?_,heval⟩
  intro hq i y
  exact (Nat.mul_le_mul_left q (hl i y)).trans (by nlinarith [Nat.mul_div_le (Fintype.card V) q])
end Separate
end PolynomialVFT
