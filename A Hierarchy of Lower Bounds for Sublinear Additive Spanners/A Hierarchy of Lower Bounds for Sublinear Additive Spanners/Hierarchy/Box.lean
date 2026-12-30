import Hierarchy.Geometry

set_option autoImplicit false
namespace Hierarchy.Geometry
noncomputable section
variable {P : Type} {h m r : ℕ}
variable (enc : P ↪ Label h m)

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
  have hy : z.2.toNat < (r+1)*(2*h+1)*m^2 := by
    have e : z.2 < (r+1 : ℤ)*(2*h+1)*m^2 := hv.2.trans_le
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by omega) (by positivity))
        (by positivity))
    rw [Int.toNat_lt hv.1]
    exact_mod_cast e
  let x : Field h m r := (fun j => ⟨_, hx j⟩, ⟨_,hy⟩)
  have e : castBox x = z :=
    Prod.ext (funext fun j => Int.toNat_of_nonneg (hu j).1) (Int.toNat_of_nonneg hv.1)
  change castBox (read r hm z) = z
  rw [← e, read_cast]

def frame (r : ℕ) (hm : 0 < m) : Frame P (Seed h m) (Field h m r) r where
  next i x a := read r hm (castBox x + shift enc a i)
  valid i x a := castBox (read r hm (castBox x + shift enc a i)) = castBox x + shift enc a i
  pos s f i := read r hm (path enc s f i)
  score s f i x := support (vec enc f) (castBox x) - support (vec enc f) (path enc s f i)
  start f i hi := by
    intro s t e
    apply path_inj enc f i
    simpa only [represent enc hm _ _ hi] using congrArg castBox e
  follows s f i hi := by
    rw [represent enc hm _ _ hi.le]
    exact ⟨represent enc hm s f hi, rfl⟩
  zero s f i hi := by rw [represent enc hm _ _ hi, sub_self]
  compare s f i x a hi ok := by
    rw [ok, path, supp_add, supp_add]
    by_cases e : a = f (side i)
    · subst a
      refine Or.inr ⟨by ring, rfl, ?_⟩
      have hh := represent enc hm s f hi
      rw [path] at hh
      rw [← cast_inj.eq_iff, ok, hh, add_left_inj,
        ← cast_inj.eq_iff (a := x), represent enc hm _ _ hi.le]
    · exact Or.inl (by linarith [maximal enc f a i e])

end
end Hierarchy.Geometry
