import PolynomialVFT.Rotate
noncomputable section
namespace PolynomialVFT
namespace Separate
open Finset
attribute [local instance] Classical.propDecidable
variable {q m B : ℕ} [NeZero q] {I : Type} [Fintype I] {V : Type} [Fintype V]


variable {t : ℕ} [NeZero t] [Nonempty I]

def rekey (w : I → Word m t) (h : I → V → ZMod q) (g : I → ZMod q)
    (i : I) (x : V) := rotate (w i) (h i x - g i)
omit [Fintype I] [Nonempty I] in
theorem rekey_quick (rank : V ≃ Fin (Fintype.card V)) (w : I → Word m t)
    (h : I → V → ZMod q) (g : I → ZMod q) {M : ℕ} (i : I) (ht : t ≤ q) (hm : m ≤ 40)
    (ha : Base rank B (h i)) : Quick rank B M (rekey w h g i) := by
  obtain ⟨k,hk,he⟩ := ha
  refine ⟨.rotated k (-g i).val t m (vector (w i)),
    ⟨hk,(-g i).val_lt,NeZero.pos _,ht,hm,fit _⟩,fun x => ⟨?_,program_length _ _ _ _⟩⟩
  have hv := congrArg ZMod.val (congrArg (· + -g i) (he x))
  simp only [ZMod.val_add,ZMod.val_natCast,Nat.mod_add_mod] at hv
  simp only [Code.run,rekey,rotate,rotateRaw,sub_eq_add_neg,ZMod.val_add,
    ← hv]
  split <;> simp [vector,ZMod.val_natCast,Nat.mod_add_mod,he]


/-- On a complete first block the new map encodes the key directly as a
permutation of the range. Relabelling preserves every collision. -/
theorem large_range (rank : V ≃ Fin (Fintype.card V)) (hn : q ≤ Fintype.card V)
    (idx : I ≃ Fin (Fintype.card I)) (h : I → V → ZMod q)
    (hl : Local rank h) (hg : Good h (4*B))
    (g : I → ZMod q) (hs : ∀ i x, (rank x).val < q → h i x = g i + ((rank x).val : ZMod q))
    (ht : t ≤ q) (hw : m ≤ 40) (ha : ∀ i, Base rank B (h i))
    (hm : m*t ≤ q) (hc : Fintype.card I ≤ t^m) {M : ℕ} (hM : Fintype.card I ≤ M) :
    Family rank q B M := by
  let w := idx.toEmbedding.trans (digitCode (NeZero.pos t) hc)
  let H := rekey w h g
  have he (i) (x y : V) : H i x = H i y ↔ h i x = h i y :=
    (rotate_inj hm (w i)).eq_iff.trans (sub_left_inj)
  have hv : Local rank H := fun i x y heq hu => hl i x y heq ((he i x y).mp hu)
  refine ⟨I,_,H,Fintype.card_pos,hM,?_,?_,local_bound hv,fun i => rekey_quick rank w h g i ht hw (ha i)⟩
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

theorem tiny (rank : V ≃ Fin (Fintype.card V)) (hn : Fintype.card V ≤ q)
    (B : ℕ) {M : ℕ} (hm : 0 < M) : Family rank q B M := by
  let h := fun (_ : Unit) (x : V) => ((rank x).val : ZMod q)
  have hi (i) : Function.Injective (h i) := by
    intro x y he
    exact low_eq rank (by rw [Nat.div_eq_of_lt ((rank x).isLt.trans_le hn),
      Nat.div_eq_of_lt ((rank y).isLt.trans_le hn)]) he
  refine ⟨Unit,_,h,Fintype.card_pos,by simp; omega,fun _ _ _ => Subsingleton.elim _ _,?_,
    local_bound (rank := rank) (fun i _ _ _ e => hi i e),fun _ => plain (simple rank B)⟩
  intro x y hxy
  simp [count,fun i => (hi i).ne hxy]

theorem trivial_range (rank : V ≃ Fin (Fintype.card V)) (B : ℕ) {M : ℕ} (hm : 0 < M) :
    Family rank 1 B M := by
  refine ⟨Unit,_,fun _ _ => 0,Fintype.card_pos,by simp; omega,
    fun _ _ _ => Subsingleton.elim _ _,?_,?_,?_⟩
  · intro x y _
    simp [count]
  · intro i y
    apply le_trans (card_le_univ _)
    simp
  · intro i
    have hh : (fun _ : V => (0 : ZMod 1)) = (fun x => ((rank x).val : ZMod 1)) := Subsingleton.elim _ _
    rw [hh]
    exact plain (simple rank B)
end Separate
end PolynomialVFT
