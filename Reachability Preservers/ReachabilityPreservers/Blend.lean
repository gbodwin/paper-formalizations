import ReachabilityPreservers.TreeInput
namespace ReachabilityPreservers.MDGC
open Run Finset
variable {V A : Type*} {L : List A} {z : Run.Trace A}

theorem ratio_clip (a b : ℚ) (l : 0 ≤ a) (h : a ≤ b) : b*clip (a/b) = a := by
  by_cases n : b = 0
  · rw [n,zero_mul];linarith
  have p := lt_of_le_of_ne (l.trans h) (Ne.symm n)
  rw [clip,max_eq_right (div_nonneg l p.le),min_eq_right ((div_le_iff₀ p).mpr (by simpa using h))]
  exact mul_div_cancel₀ _ n

def portion (w : A → ℚ) (k : A → Rates) (a : A) := w a*clip (k a [])

def blend (z : Run.Trace A) (w : A → ℚ) (k : A → Rates) : Tree V → Rates
  | .nil | .leaf _ => 0
  | .gate _ _ t => combineRates 0 (blend z w (fun a => descend (k a) false) t) 0
  | .fork l r =>
    let v := portion w k
    combineRates (z v / z w)
      (blend z v (fun a => descend (k a) false) l)
      (blend z v (fun a => descend (k a) true) r)

variable [LinearOrder V]

theorem blended (h : Lin L z) (g : Label V) (k : A → Rates) (w : A → ℚ)
    (nn : ∀ a, 0 ≤ w a) (t : Tree V) (x : Rates) (p : ℚ) (u : Addr) :
    z (fun a => w a * support g (k a) p (fill x u t)) =
      z w * support g (blend z w k t) p (fill x u t) := by
  induction t generalizing w k p u with
  | nil | leaf => exact h.mul _ _
  | gate E q t i =>
    simp only [fill,support,blend,descendL]
    exact i _ _ nn _ _
  | fork l r i j =>
    let v := portion w k
    have a (b) : 0 ≤ v b := mul_nonneg (nn b) (clips _).1
    have b : z v ≤ z w := by
      have s : 0 ≤ z (fun b => w b-v b) := h.nn (fun b _ => sub_nonneg.mpr
        (mul_le_of_le_one_right (nn b) (clips _).2))
      rw [h.sub] at s
      exact sub_nonneg.mp s
    have e := ratio_clip _ _ (h.nn fun b _ => a b) b
    let F := fun b : A => support g (descend (k b) false) p (fill x (false::u) l)
    let R := fun b : A => support g (descend (k b) true) p (fill x (true::u) r)
    calc
      _ = z (fun b => (w b-v b)*p + (v b*F b + v b*R b)) := by
        apply h.ext
        intro b _
        simp only [fill,support,v,portion,F,R]
        ring
      _ = _ := by
        rw [h.add,h.mul,h.sub,h.add (fun b => v b*F b) (fun b => v b*R b)]
        dsimp only [F,R]
        rw [i _ v a p _,j _ v a p _]
        simp only [blend,fill,support,descendL,descendR,combineNil]
        change _ = z w * ((1-clip (z v/z w))*p + clip (z v/z w)*_)
        conv_rhs => rw [mul_add,← mul_assoc,← mul_assoc (z w),mul_sub,mul_one,e,mul_add (z v)]
end ReachabilityPreservers.MDGC
