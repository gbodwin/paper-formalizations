import Generate.Packets
noncomputable section
namespace PolynomialVFT.Generate
open Separate Finset
attribute [local instance] Classical.propDecidable
variable {V I : Type} [Fintype V] [Fintype I] [Nonempty I] {q B M : ℕ} [NeZero q]

theorem neg_digit (x : ℕ) :
    (q - x%q)%q = (-(x : ZMod q)).val := by
  have h : ((q - x%q : ℕ) : ZMod q) = -(x : ZMod q) := by
    rw [Nat.cast_sub (Nat.mod_lt _ (NeZero.pos q)).le,ZMod.natCast_self,ZMod.natCast_mod,zero_sub]
  rw [← h,ZMod.val_natCast]

theorem produce_rotated (rank : V ≃ Fin (Fintype.card V)) (hn : q ≤ Fintype.card V)
    (idx : I ≃ Fin (Fintype.card I)) (h : I → V → ZMod q)
    (hl : Local rank h) (hg : Good h (4*B))
    (g : I → ZMod q) (hs : ∀ i x, (rank x).val < q → h i x = g i + ((rank x).val : ZMod q))
    (kern : ℕ → Kernel) (ha : ∀ i, Encodes rank B (kern (idx i).val) (h i))
    [NeZero (q/40)] (hc : Fintype.card I ≤ (q/40)^40)
    (hM : Fintype.card I ≤ M) :
    Delivers rank q B M (rotations q (depth V) (Fintype.card I) kern) := by
  have hm := Nat.mul_div_le q 40
  let w := idx.toEmbedding.trans (digitCode (NeZero.pos (q/40)) hc)
  let H := rekey w h g
  have he (i) (x y : V) : H i x = H i y ↔ h i x = h i y :=
    (rotate_inj hm (w i)).eq_iff.trans (sub_left_inj)
  have hv : Local rank H := fun i x y heq hu => hl i x y heq ((he i x y).mp hu)
  refine ⟨I,inferInstance,H,idx,Fintype.card_pos (α:=I),hM,?_,?_,local_bound hv,?_⟩
  · intro i j hij
    apply w.injective
    apply rotate_distinct hm
    funext z
    let x := rank.symm ⟨z.val,z.val_lt.trans_le hn⟩
    have hr : (rank x).val = z.val := by simp [x]
    have hx : (rank x).val < q := hr ▸ z.val_lt
    have hz := congrFun hij x
    unfold H rekey at hz
    rw [hs i x hx,hs j x hx,hr,ZMod.natCast_zmod_val,add_sub_cancel_left,
      add_sub_cancel_left] at hz
    exact hz
  · intro x y hxy
    rw [count_congr (fun i => he i x y)]
    nlinarith only [hg x y hxy,Nat.zero_le (Fintype.card I)]
  · intro i
    let k := kern (idx i).val
    have hh := NeZero.pos q
    let z := rank.symm ⟨0,hh.trans_le hn⟩
    have hz : (rank z).val = 0 := by simp [z]
    have ho : ((k.run (depth V) (stages (depth V)) q 0).1 : ZMod q) = g i := by
      have := (ha i).2 z
      rw [hs i z (by omega),hz,Nat.cast_zero,add_zero] at this
      exact this
    have hpack : packet (q/40) 40 (idx i).val = vector (w i) := by
      change packet _ _ _ = vector (digits (q/40) 40 (idx i).val)
      simp only [packet,vector,dig_spec]
    have hc' : (rotations q (depth V) (Fintype.card I) kern).atKey (idx i).val =
        Code.rotated k (-g i).val (q/40) 40 (vector (w i)) := by
      dsimp only [rotations]
      rw [neg_digit,hpack]
      unfold k at *
      rw [ho]
    dsimp only
    erw [hc']
    refine ⟨⟨(ha i).1,(-g i).val_lt,NeZero.pos _,Nat.div_le_self _ _,le_rfl,fit _⟩,?_⟩
    intro x
    have hx := (ha i).2 x
    have hu := congrArg ZMod.val (congrArg (· + -g i) hx)
    simp only [ZMod.val_add,ZMod.val_natCast,Nat.mod_add_mod] at hu
    unfold k
    simp only [Code.run,H,rekey,rotate,rotateRaw,sub_eq_add_neg,ZMod.val_add,← hu]
    split <;> simp [vector,ZMod.val_natCast,Nat.mod_add_mod,hx]

theorem produce (rank : V ≃ Fin (Fintype.card V)) (hq : 1 < q) (hn : q ≤ Fintype.card V)
    (hb : 1 ≤ B) (idx : I ≃ Fin (Fintype.card I)) (h : I → V → ZMod q)
    (hl : Local rank h) (hg : Good h (4*B))
    (g : I → ZMod q) (hs : ∀ i x, (rank x).val < q → h i x = g i + ((rank x).val : ZMod q))
    (kern : ℕ → Kernel) (ha : ∀ i, Encodes rank B (kern (idx i).val) (h i))
    (hc : Fintype.card I ≤ size q B (depth V)) :
    Delivers rank q B (limit q B (depth V))
      (finish (Fintype.card V) q B (depth V) (Fintype.card I) kern) := by
  have ht : 1 ≤ depth V := by unfold depth; omega
  unfold finish
  split
  · rename_i hbig
    let : NeZero (q/40) := ⟨by have := hbig.1; omega⟩
    exact produce_rotated rank hn idx h hl hg g hs kern ha (big_size hbig ht hc)
      (standard_size ht hb hc)
  rename_i hsmall
  have hM := small_size ht hb hsmall hc
  let K := Fintype.card I
  let t := Nat.log q (4*B*K) + 1
  have hk : 0 < K := Fintype.card_pos
  have ht' : 4*B*K ≤ q^t := (Nat.lt_pow_succ_log_self hq _).le
  have hu : q^t*q ≤ limit q B (depth V) := by
    unfold t
    rw [pow_succ,mul_assoc,← pow_two]
    exact (Nat.mul_le_mul_right _ (Nat.pow_log_le_self q (by positivity))).trans hM
  dsimp only
  split
  · rename_i hvol
    let j := fun w : Word t q => h (pick idx w)
    refine produce_marked rank j hq _ ?_ (fun w => hl (pick idx w)) ?_ hvol hu
    · intro w
      simpa only [j,pick,Equiv.apply_symm_apply] using ha (pick idx w)
    · intro x y he _ _
      rw [words]
      exact weighted hb ht' (hg x y he) (spread idx (fun i => h i x = h i y))
  · rename_i hvol
    let d := (Fintype.card V-1)/q
    have hd : d*q < Fintype.card V := (Nat.div_mul_le_self _ _).trans_lt (by omega)
    have hd' : d ≤ t := Nat.le_of_mul_le_mul_right (hd.le.trans (le_of_not_gt hvol)) (by omega)
    let j := fun (_ : Word d q) (x : V) => ((rank x).val : ZMod q)
    refine produce_marked rank j hq _ (fun _ => ⟨trivial,fun _ => by simp [Kernel.run,j]⟩)
      (fun _ _ _ => low_eq rank) ?_ hd
      ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hd')).trans hu)
    intro x y he hx hy
    have hm (z : V) : (rank z).val/q ≤ d := Nat.div_le_div_right
      (by have := (rank z).isLt; omega)
    have hxy := le_antisymm ((hm x).trans hy) ((hm y).trans hx)
    have hv (w : Word d q) : j w x ≠ j w y := fun e => he (low_eq rank hxy e)
    simp [count,hv]
end PolynomialVFT.Generate
