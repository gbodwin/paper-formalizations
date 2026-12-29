import Drop.Coordinates

noncomputable section
namespace PolynomialVFT.Drop
open Module Finset Generate Generate.Field FieldDomain
attribute [local instance] Classical.propDecidable
variable {p r d n : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
variable (b : Basis (Fin (r+1)) (ZMod p) K)

theorem recover {x y : ℕ} (hh : x/p^r = y/p^r)
    (he : project b (dataAt b d x).2 = project b (dataAt b d y).2) : x = y := by
  rw [coords,coords] at he
  have h := digits_injective (NeZero.pos p) r (Nat.mod_lt x (NeZero.pos _))
    (Nat.mod_lt y (NeZero.pos _)) he
  rw [← Nat.div_add_mod x (p^r),h,hh,Nat.div_add_mod]

theorem rows {x y : ℕ} (hh : x/p^r = y/p^r)
    {a : K} (he : view b d a x = view b d a y) : x = y := by
  simp only [view,raw,fieldHash,add,high,hh] at he
  exact recover b hh (add_left_cancel he)

theorem bucket (a : K) (z : Fin r → ZMod p) :
    count (fun x : Fin n => view b d a x.val = z) ≤ (n-1)/p^r+1 := by
  let g (x : Fin n) : Fin ((n-1)/p^r+1) :=
    ⟨x.val/p^r,Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : x.val ≤ n-1))⟩
  rw [count_def,← Fintype.card_fin ((n-1)/p^r+1),← card_univ]
  apply card_le_card_of_injOn g
  · exact fun _ _ => mem_univ _
  intro x hx y hy he
  exact Fin.ext (rows b (congrArg Fin.val he)
    ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm))

def liftAt (d y : ℕ) (c : ZMod p) :=
  ((dataAt b d y).1,(dataAt b d y).2 + shift b c)

theorem apart {x y : ℕ} (hx : x < (p^(r+1))^d*p^r) (hy : y < (p^(r+1))^d*p^r)
    (hne : x ≠ y) (c : ZMod p) : dataAt b d x ≠ liftAt b d y c := by
  intro he
  have ht := congrArg Prod.fst he
  change (dataAt b d x).1 = (dataAt b d y).1 at ht
  rw [high,high] at ht
  have hh := digits_injective (NeZero.pos (p^(r+1))) d
    ((Nat.div_lt_iff_lt_mul (NeZero.pos _)).mpr hx)
    ((Nat.div_lt_iff_lt_mul (NeZero.pos _)).mpr hy)
    (funext fun i => (labels b).injective (congrFun ht i))
  have hv : (dataAt b d x).2 = (dataAt b d y).2 + shift b c := congrArg Prod.snd he
  exact hne (recover (d:=d) b hh (by rw [hv,add,kernel,add_zero]))

variable [Fintype K]

theorem collisions {x y : ℕ} (hx : x < (p^(r+1))^d*p^r) (hy : y < (p^(r+1))^d*p^r)
    (hne : x ≠ y) :
    count (fun a => view b d a x = view b d a y) ≤ p*d := by
  let P (c : ZMod p) (a : K) := raw b d a x = fieldHash a (liftAt b d y c)
  refine le_trans (count_mono ?_) ((count_some univ P).trans ?_)
  · intro a ha
    obtain ⟨c,hc⟩ := ambiguity b ha
    exact ⟨c,mem_univ _,by simpa only [P,raw,fieldHash,liftAt,add_assoc] using hc⟩
  · calc
      _ ≤ ∑ _c : ZMod p, d := sum_le_sum fun c _ =>
        (theorem52 K d).1 _ _ (apart b hx hy hne c)
      _ = _ := by simp [ZMod.card]

end PolynomialVFT.Drop
