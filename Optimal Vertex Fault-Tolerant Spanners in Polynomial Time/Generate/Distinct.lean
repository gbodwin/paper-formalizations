import Generate.Produce
noncomputable section
namespace PolynomialVFT.Generate
open Separate Finset
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] {q B : ℕ} [NeZero q]

theorem kernel_eq {p r : ℕ} [NeZero p] [NeZero r] (j : Keys p r) :
    kernel p r (index p r j).val =
      .poly p r j.1.val j.2.1.val j.2.2.1.val j.2.2.2.val := by
  have hr := NeZero.pos r
  have h := unpack (serial p) (combine (serial r) (combine (serial r) (serial r))) j (by positivity)
  have h' := unpack (serial r) (combine (serial r) (serial r)) j.2 (by positivity)
  have h'' := unpack (serial r) (serial r) j.2.2 hr
  simp only [kernel,index,h.1,h.2,h'.1,h'.2,h''.1,h''.2]
  rfl

theorem computed (rank : V ≃ Fin (Fintype.card V)) (hq : 1 < q) (hn : q ≤ Fintype.card V)
    (hb : 1 ≤ B) {p r : ℕ} [Fact p.Prime] [Fact r.Prime]
    (hp : 4*q*(4*B)*depth V ≤ p) (hp' : p ≤ 8*q*(4*B)*depth V)
    (hr : 8*q*(4*B)*stages (depth V) ≤ r) (hr' : r ≤ 16*q*(4*B)*stages (depth V)) :
    Delivers rank q B (limit q B (depth V))
      (finish (Fintype.card V) q B (depth V) (p*(r*(r*r))) (kernel p r)) := by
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
  have hc : Fintype.card (Keys p r) = p*(r*(r*r)) := by
    simp only [Keys,Seeds,Fintype.card_prod,ZMod.card]
  let idx := (index p r).trans (finCongr hc.symm)
  rw [← hc]
  apply produce rank hq hn hb idx h _ (delta_collision rank g c hp hr hd)
    (fun i => twoLevel g q c i z) _ (kernel p r) _ (sized hp' hr')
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
    change Encodes rank B (kernel p r (index p r j).val) (h j)
    rw [kernel_eq]
    refine ⟨⟨hp',hr',j.1.val_lt,j.2.1.val_lt,j.2.2.1.val_lt,j.2.2.2.val_lt⟩,fun x => ?_⟩
    rw [Kernel.run,realize rank hm hu j x,ZMod.natCast_zmod_val]

theorem made (rank : V ≃ Fin (Fintype.card V)) (hb : 1 ≤ B) :
    Delivers rank q B (limit q B (depth V)) (factory (Fintype.card V) q B) := by
  have hl : 1 ≤ depth V := by unfold depth; omega
  have hq := NeZero.pos q
  unfold factory
  split
  · rename_i ht
    let h := fun (_ : Fin 1) (x : V) => ((rank x).val : ZMod q)
    have hh : Local rank h := fun _ _ _ => low_eq rank
    have hv : 0 < limit q B (depth V) := by unfold limit; positivity
    refine ⟨Fin 1,inferInstance,h,Equiv.refl _,show 0 < 1 by decide,hv,
      fun _ _ _ => Subsingleton.elim _ _,?_,local_bound hh,?_⟩
    · intro x y he
      rcases ht with hn|h1
      · have hm (i) : h i x ≠ h i y := fun hz => he (hh i x y (by
          rw [Nat.div_eq_of_lt ((rank x).isLt.trans_le hn),
            Nat.div_eq_of_lt ((rank y).isLt.trans_le hn)]) hz)
        simp [count,hm]
      · rw [show B*q = B by rw [h1,mul_one]]
        exact Nat.mul_le_mul (by omega) (card_le_univ _)
    · intro i
      exact ⟨trivial,fun x => by simp [Code.run,Kernel.run,h]⟩
  · rename_i ht
    have hd : 1 ≤ stages (depth V) := by unfold stages; omega
    obtain ⟨p,hp,hp0,hp1,ep⟩ := prime_choice (4*q*(4*B)*depth V) (by positivity)
    obtain ⟨r,hr,hr0,hr1,er⟩ := prime_choice (8*q*(4*B)*stages (depth V)) (by positivity)
    let : Fact p.Prime := ⟨hp⟩
    let : Fact r.Prime := ⟨hr⟩
    subst p r
    exact computed (p:=(search (4*q*(4*B)*depth V)).1) (r:=(search (8*q*(4*B)*stages (depth V))).1) rank (by omega) (by omega) hb hp0.le (by nlinarith only [hp1])
      hr0.le (by nlinarith only [hr1])

/-- The actual saved descriptor array, indexed bijectively by distinct maps.
The proof works from the integer precision and never tests a real comparison. -/
theorem generated51 (rank : V ≃ Fin (Fintype.card V)) (δ : ℝ) (hd : 1 < δ)
    (q : ℕ) [NeZero q] :
    let B := precision δ
    let g := factory (Fintype.card V) q B
    let a := save g
    0 < a.size ∧ a.size ≤ 2^54*B^7*q^4*(depth V)^2 ∧
    ∃ (I : Type) (_ : Fintype I) (h : I → V → ZMod q) (e : I ≃ Fin a.size),
      Function.Injective h ∧
      (∀ x y, x ≠ y → (count (fun i => h i x = h i y) : ℝ)/Fintype.card I ≤ δ/q) ∧
      (∀ i y, count (fun x => h i x = y) ≤ Fintype.card V/q+1) ∧
      (q ≤ Fintype.card V → Balanced h q) ∧
      ∀ i, let c := a[e i]
           c.small (depth V) (stages (depth V)) q B (limit q B (depth V)) ∧
           ∀ x, let y := c.run (depth V) (stages (depth V)) q (rank x).val
                (y.1 : ZMod q) = h i x ∧ y.2 ≤ 10*depth V+27 := by
  intro B g a
  have hz : a.size = g.countKeys := by simp [a,save]
  obtain ⟨I,fi,h,e,hp,hm,hi,hc,hl,he⟩ := made (q:=q) rank (precision_bounds hd).1
  have hk : Fintype.card I = g.countKeys := (Fintype.card_congr e).trans (Fintype.card_fin _)
  refine ⟨by rw [hz]; exact hp,by rw [hz]; exact hm,I,fi,h,e.trans (finCongr hz.symm),
    hi,fun x y hxy => delta_cast (NeZero.pos q) (hk.symm ▸ hp)
      (precision_bounds hd).1 (precision_bounds hd).2.1 (hc x y hxy),hl,?_,?_⟩
  · intro hq i y
    exact (Nat.mul_le_mul_left q (hl i y)).trans (by nlinarith [Nat.mul_div_le (Fintype.card V) q])
  · intro i
    have hs : a[(e.trans (finCongr hz.symm)) i] = g.atKey (e i).val := by
      have ht : a[((e.trans (finCongr hz.symm)) i).val]? = some (g.atKey (e i).val) := saved g (e i)
      rw [Array.getElem?_eq_getElem (by exact ((e.trans (finCongr hz.symm)) i).isLt)] at ht
      exact Option.some.inj ht
    dsimp only
    rw [hs]
    exact ⟨(he i).1,fun x => ⟨(he i).2 x,program_length _ _ _ _⟩⟩

end PolynomialVFT.Generate
