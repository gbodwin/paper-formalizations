import VFTEmulators.BridgeLevels
namespace VFTEmulators.FilterFan
open Finset
open scoped ENNReal
noncomputable section
variable {V : Type} {G H : Graph V} {w : Weight V} {x u z y : V} {F : Finset V}

def unitLeg (G H : Graph V) (w : Weight V) (x y : V) :=
  Adj G x y ∧ Adj H x y ∧ w x y ≤ 1

theorem short (h : unitLeg G H w x y) (hx : x ∉ F) (hy : y ∉ F) :
    cost G H w F x y ≤ 1 :=
  (edge _ hx hy h.2.1).trans ((edge _ hx hy h.1).trans h.2.2)

theorem suppress (A : Finset V) (size : A.card = 3)
    (legs : ∀ a ∈ A, unitLeg G H w x a ∧ unitLeg G H w a u)
    (xy : Adj H x y) (yz : unitLeg G H w y z) (zu : unitLeg G H w z u)
    (zy : w z y ≤ 1) (uz : w u z ≤ 1) (xu : Adj G x u) (weight : w x u = 1)
    (ny : y ∉ A) (nz : z ∉ A) :
    covered G H w 3 5 x u := by
  intro F sz hx hu
  rw [weight,mul_one]
  by_cases sub : A ⊆ F
  · have eq := eq_of_subset_of_card_le sub (sz.trans_eq size.symm)
    subst F
    have a := (tri G w A x u y).trans (add_le_add ((edge w hx hu xu).trans_eq weight)
      ((tri G w A u z y).trans (add_le_add ((edge w hu nz zu.1.rev).trans uz)
        ((edge w nz ny yz.1.rev).trans zy))))
    exact (tri H _ A x y u).trans ((add_le_add ((edge _ hx ny xy).trans a)
      ((tri H _ A y z u).trans (add_le_add (short yz ny nz) (short zu nz hu)))).trans (by norm_num))
  obtain ⟨a,ha,out⟩ := not_subset.mp sub
  exact (tri H _ F x a u).trans ((add_le_add (short (legs a ha).1 hx out)
    (short (legs a ha).2 out hu)).trans (by norm_num))

theorem isolate (sz : F.card ≤ 3) (hx : x ∉ F) (hu : u ∉ F) (ne : x ≠ u)
    (wt : w x u = 1) (alone : ∀ y, Adj H x y → y ∈ F) :
    forces G H w 3 5 x u F := by
  refine ⟨sz,hx,hu,?_⟩
  rw [wt,mul_one]
  apply lt_of_lt_of_le (ENNReal.natCast_lt_top _)
  apply le_dist
  intro c p
  cases p with
  | nil => exact (ne rfl).elim
  | cons _ e rest => exact (rest.start (alone _ e)).elim

theorem final_test (kind : V → Side) {v : V} (hu : kind u = .start) (hv : kind v = .finish)
    (low : ∀ a b, Adj G a b → 1 ≤ w a b)
    (input : ∀ a b, a ∉ F → b ∉ F → Adj G a b →
      (physical (kind a) (kind b) || physical (kind b) (kind a)) = true)
    (out : ∀ a b, a ∉ F → b ∉ F → Adj H a b →
      (allowed (kind a) (kind b) || allowed (kind b) (kind a)) = true)
    (sz : F.card ≤ 3) (nu : u ∉ F) (nv : v ∉ F) (wt : w u v * 16 = 17) :
    forces G H w 3 5 u v F := by
  refine ⟨sz, nu, nv, lt_of_lt_of_le ?_ (barrier kind hu hv low input out)⟩
  by_contra! bad
  have h := mul_le_mul' bad (le_refl (16 : ℝ≥0∞))
  rw [mul_assoc,wt] at h
  norm_num at h
end
end VFTEmulators.FilterFan
