import Transfer.FromPowers
noncomputable section
namespace PolynomialVFT.Range52
open Separate Finset
attribute [local instance] Classical.propDecidable
variable {V I A : Type} [Fintype V] [Fintype I] [Nonempty I] [Fintype A] {q D m : ℕ}

theorem wide_scale (hm : 1 ≤ m) (hs : q ≤ D^(2*m)) (hd : 512 ≤ D) :
    2*q^2*16^(8*m) ≤ (1+D)^(8*m) := by
  have hh : 2*16^(8*m) ≤ D^(4*m) := by
    apply le_trans (Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega : m ≠ 0) 2))
    rw [pow_mul 16,← mul_pow,pow_mul D]
    exact Nat.pow_le_pow_left (le_trans (by decide) (Nat.pow_le_pow_left hd 4)) m
  apply le_trans _ (Nat.pow_le_pow_left (show D ≤ 1+D by omega) (8*m))
  rw [mul_comm 2,mul_assoc]
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left hs 2) hh).trans
  rw [← pow_mul,← pow_add,show 2*m*2+4*m=8*m by ring]

theorem sparse (P : A → Prop) (hq : 0 < q) (hm : 1 ≤ m) (hs : q ≤ D^(2*m)) (hd : 512 ≤ D)
    (hp : q * count P ≤ 2 * Fintype.card A) :
    (2*q^2)^D * count (fun x : Fin ((8*m)*q) → A => (8*m)*D ≤ trials P x) ≤
      Fintype.card (Fin ((8*m)*q) → A) := by
  have h := Nat.pow_le_pow_left (growth (D := D) hq hp) (8*m)
  rw [← pow_mul,mul_pow,← pow_mul,← pow_mul,mul_comm q (8*m),mul_comm D (8*m)] at h
  have h' := Nat.pow_le_pow_left (wide_scale hm hs hd) D
  rw [mul_pow,← pow_mul,← pow_mul] at h'
  rw [Fintype.card_fun,Fintype.card_fin]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 16^((8*m)*D) by positivity)
  rw [← mul_assoc,mul_comm _ ((2*q^2)^D)]
  exact (Nat.mul_le_mul_right _ h').trans ((moment P _ _ _).trans h)

theorem choose_rows [Nonempty A] (h : A → V → ZMod q) (hq : 0 < q) (hm : 1 ≤ m) (hs : q ≤ D^(2*m))
    (hd : 512 ≤ D) (hn : Fintype.card V ≤ q^D)
    (hg : ∀ x y, x ≠ y → q * count (fun i => h i x = h i y) ≤ 2*Fintype.card A) :
    ∃ r : Fin ((8*m)*q) → A, ∀ x y, x ≠ y →
      count (fun i => h (r i) x = h (r i) y) < (8*m)*D := by
  let U : Finset (V × V) := univ.filter (fun z => z.1 ≠ z.2)
  let P := fun (z : V × V) (r : Fin ((8*m)*q) → A) =>
    (8*m)*D ≤ trials (fun i => h i z.1 = h i z.2) r
  have hu : 2*U.card ≤ (2*q^2)^D := by
    rw [mul_pow,pow_right_comm]
    apply Nat.mul_le_mul (Nat.le_self_pow (by omega : D ≠ 0) 2)
    apply (card_le_univ U).trans
    rw [Fintype.card_prod,← pow_two]
    exact Nat.pow_le_pow_left hn 2
  have hb := union_bound U P 2 _ (by positivity) hu
    (fun z hz => sparse _ hq hm hs hd (hg _ _ (mem_filter.mp hz).2))
  by_contra! hf
  have hall : (fun r => ∃ z ∈ U, P z r) = fun _ => True := by
    funext r
    obtain ⟨x,y,hxy,h⟩ := hf r
    exact propext (iff_true_intro ⟨(x,y),mem_filter.mpr ⟨mem_univ _,hxy⟩,h⟩)
  rw [hall] at hb
  rw [show count (fun _ : Fin ((8*m)*q) → A => True) = Fintype.card (Fin ((8*m)*q) → A) by simp [count]] at hb
  have := Fintype.card_pos (α := Fin ((8*m)*q) → A)
  omega
variable [NeZero q]

/-- Preserve multiplicities by giving every sampled function its own output
permutation. Two cyclic shifts on disjoint intervals suffice. -/
theorem pack_rows (rank : V ≃ Fin (Fintype.card V)) (hm0 : 1 ≤ m) (hq : 32*m+2 ≤ q)
    (hn : q ≤ Fintype.card V) (hvol : Fintype.card V ≤ q^D) (hd : 512 ≤ D)
    (hs : q ≤ D^(2*m)) (h : I → V → ZMod q) (hl : Local rank h)
    (hg : Good h 1) (g : I → ZMod q)
    (hf : ∀ i x, (rank x).val < q → h i x = g i + ((rank x).val : ZMod q))
    (ha : ∀ i, Base rank 1 (h i)) : Supply rank q D ((8*m)*q) := by
  have hgood : ∀ x y, x ≠ y → q * count (fun i => h i x = h i y) ≤ 2*Fintype.card I := by
    simpa only [Good,one_mul] using hg
  obtain ⟨r,hr⟩ := choose_rows h (NeZero.pos q) hm0 hs hd hvol hgood
  have : NeZero (q/2) := ⟨by omega⟩
  have hm : 2*(q/2) ≤ q := by omega
  have hc : (8*m)*q ≤ (q/2)^2 := by
    have hl : 2*(8*m)+1 ≤ q/2 := by omega
    have ht := Nat.mul_le_mul_left (8*m) (show q ≤ 2*(q/2)+1 by omega)
    nlinarith only [ht,hl,Nat.mul_le_mul_right (q/2) hl]
  let w := digitCode (NeZero.pos (q/2)) hc
  let H := rekey w (h ∘ r) (g ∘ r)
  have he (i) (x y : V) : H i x = H i y ↔ h (r i) x = h (r i) y :=
    (rotate_inj hm (w i)).eq_iff.trans (sub_left_inj)
  have hv : Local rank H := fun i x y heq hu => hl _ x y heq ((he i x y).mp hu)
  refine ⟨Fin ((8*m)*q),_,H,by rw [Fintype.card_fin];exact Nat.mul_pos (by omega) (by omega),le_of_eq (Fintype.card_fin _),?_,?_,?_,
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

theorem wide (rank : V ≃ Fin (Fintype.card V)) (hm0 : 1 ≤ m) (hq : 32*m+2 ≤ q)
    (hn : q ≤ Fintype.card V) (hvol : Fintype.card V ≤ q^D) (hd : 512 ≤ D)
    (hs : q ≤ D^(2*m)) : Supply rank q D ((8*m)*q) := by
  have hpos : 0 < q := by omega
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
  apply pack_rows rank hm0 hq hn hvol hd hs h _ (delta_collision rank g c hp0.le hr0.le ht)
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
