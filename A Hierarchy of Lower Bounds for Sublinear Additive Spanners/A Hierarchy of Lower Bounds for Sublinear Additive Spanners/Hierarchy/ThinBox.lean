import Hierarchy.Thin

set_option autoImplicit false
namespace Hierarchy.Thin
noncomputable section
variable {P : Type} {h m r : ℕ}
variable (enc : Encoding P h m)

def origin (h r : ℕ) (hm : 0 < m) : Field h m r :=
  (fun _ => ⟨0, by positivity⟩, ⟨0, by positivity⟩)

def read (r : ℕ) (hm : 0 < m) (z : Space h) : Field h m r :=
  letI : Nonempty (Field h m r) := ⟨origin h r hm⟩
  Function.invFun castBox z

theorem read_cast (hm : 0 < m) (x : Field h m r) :
    read r hm (castBox x) = x := by
  let : Nonempty (Field h m r) := ⟨origin h r hm⟩
  exact Function.leftInverse_invFun cast_inj x

theorem represent (hm : 0 < m) (s : Seed h m) (f : Bool → P) {i : ℕ} (hi : i ≤ r) :
    castBox (read r hm (path enc s f i)) = path enc s f i := by
  let z := path enc s f i
  obtain ⟨hu,hv⟩ := path_bound enc s f i
  have hx : ∀ j, (z.1 j).toNat < (r+1)*m := by
    intro j
    have e : z.1 j < (r+1 : ℤ)*m := (hu j).2.trans_le
      (mul_le_mul_of_nonneg_right (by omega) (by positivity))
    rw [Int.toNat_lt (hu j).1]
    exact_mod_cast e
  have hy : z.2.toNat < (r+1)*(h+1)*m^2 := by
    have e : z.2 < (r+1 : ℤ)*(h+1)*m^2 := hv.2.trans_le
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by omega) (by positivity))
        (by positivity))
    rw [Int.toNat_lt hv.1]
    exact_mod_cast e
  let x : Field h m r := (fun j => ⟨_, hx j⟩, ⟨_,hy⟩)
  have e : castBox x = z :=
    Prod.ext (funext fun j => Int.toNat_of_nonneg (hu j).1) (Int.toNat_of_nonneg hv.1)
  change castBox (read r hm z) = z
  rw [← e, read_cast]

def frame {Q : Type} (ask : Q → Bool → P)
    (distinguish : ∀ b q a, (∃ q', ask q' b = a) →
      dir enc a b = dir enc (ask q b) b → a = ask q b)
    (r : ℕ) (hm : 0 < m) : Track ask (Seed h m) (Field h m r) r where
  next i x a := read r hm (castBox x + shift enc a i)
  valid i x a := (∃ q, ask q (side i) = a) ∧ castBox (read r hm (castBox x + shift enc a i)) = castBox x + shift enc a i
  pos s f i := read r hm (path enc s (ask f) i)
  score s f i x := support (vec enc (ask f)) (castBox x) - support (vec enc (ask f)) (path enc s (ask f) i)
  start f i hi := by
    intro s t e
    apply path_inj enc (ask f) i
    simpa only [represent enc hm _ _ hi] using congrArg castBox e
  follows s f i hi := by
    rw [represent enc hm _ _ hi.le]
    exact ⟨⟨⟨f,rfl⟩,represent enc hm s (ask f) hi⟩, rfl⟩
  zero s f i hi := by rw [represent enc hm _ _ hi, sub_self]
  compare s f i x a hi ok := by
    rw [ok.2, path, supp_add, supp_add]
    by_cases e : a = ask f (side i)
    · subst a
      refine Or.inr ⟨by ring, rfl, ?_⟩
      have hh := represent enc hm s (ask f) hi
      rw [path] at hh
      rw [← cast_inj.eq_iff, ok.2, hh, add_left_inj,
        ← cast_inj.eq_iff (a := x), represent enc hm _ _ hi.le]
    · exact Or.inl (by linarith [maximal enc (ask f) a i (fun w => e (distinguish _ _ _ ok.1 w))])

end
end Hierarchy.Thin

