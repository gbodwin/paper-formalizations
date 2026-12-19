import OnlineReachabilityPreservers.ShoreTight

/-! For distinct lower bins, exclude the second lower bin from the first
upper bin and its successor. Together with a common label this forces
a skipped bin on each surviving tight pair. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Shore
open Finset Comparison Detour
variable {n p W g b : ℕ} {src rows : Family n p}

/-- An edge with two different occupied bins and at least one whole
bin between the two score intervals. -/
def Across (src rows : Family n p) (W g : ℕ) (i : Fin p) (x y : Fin n) :=
  Tight src rows W i x y ∧ highEnd src W i x / g + 2 ≤ lowEnd src W i y / g

theorem Across.gap {i : Fin p} {x y : Fin n} (e : Across src rows W g i x y) (pg : 0 < g) :
    highEnd src W i x + g < lowEnd src W i y := by
  have le := Nat.mul_le_mul_right g e.2
  have lo := Nat.lt_mul_div_succ (highEnd src W i x) pg
  have hi := Nat.div_mul_le_self (lowEnd src W i y) g
  rw [add_mul] at le
  rw [mul_add,mul_one,mul_comm g] at lo
  omega

def BinLabels (src rows : Family n p) (W g b : ℕ) :=
  ∃ c : Fin p → Fin n → Fin b, ∀ i, ∀ x ∈ rows i, ∀ y ∈ rows i,
    lowEnd src W i x / g = highEnd src W i x / g →
    lowEnd src W i x / g = lowEnd src W i y / g →
    c i x = c i y → lowEnd src W i x = lowEnd src W i y

theorem BinLabels.all (src rows : Family n p) (W : ℕ) (pg : 0 < g) :
    BinLabels src rows W g g := by
  refine ⟨fun i x => ⟨lowEnd src W i x % g,Nat.mod_lt _ pg⟩,?_⟩
  intro i x _ y _ _ eq same
  have h : lowEnd src W i x % g = lowEnd src W i y % g := congrArg Fin.val same
  have a := Nat.mod_add_div (lowEnd src W i x) g
  have d := Nat.mod_add_div (lowEnd src W i y) g
  rw [h,eq,d] at a
  exact a.symm

theorem BinLabels.wide (pg : 0 < g)
    (wide : ∀ i, ∀ x ∈ rows i, lowEnd src W i x + g ≤ highEnd src W i x) :
    BinLabels src rows W g 1 := by
  refine ⟨fun _ _ => 0,?_⟩
  intro i x hx y _ eq
  have h : (lowEnd src W i x + g) / g ≤ highEnd src W i x / g := Nat.div_le_div_right (wide i x hx)
  rw [Nat.add_div_right _ pg] at h
  omega

theorem separate_bins (ss : ∀ i, (rows i).Nodup) (src : Family n p) (W g : ℕ) :
    ∃ out : Family n p, (∀ i, (out i).Sublist (rows i)) ∧ mass rows ≤ 8 * mass out ∧
      ∀ i, ∀ x ∈ out i, ∀ y ∈ out i, lowEnd src W i x / g ≠ lowEnd src W i y / g →
        lowEnd src W i y / g ≠ highEnd src W i x / g ∧
        lowEnd src W i y / g ≠ highEnd src W i x / g + 1 := by
  let K := Fin (n+2)
  let a (t : Fin p × Fin n) := lowEnd src W t.1 t.2 / g
  let d (t : Fin p × Fin n) := highEnd src W t.1 t.2 / g
  have bound (t) : d t ≤ n :=
    (Nat.div_le_self ..).trans (max_le (Nat.le_of_lt_succ (left src W t.1 t.2).isLt)
      (Nat.le_of_lt_succ (right src W t.1 t.2).isLt))
  have le (t) : a t ≤ d t := Nat.div_le_div_right min_le_max
  let key (t) : K := ⟨a t,by have := le t; have := bound t; omega⟩
  let start (t) : K := ⟨d t,by have := bound t; omega⟩
  let next (t) : K := ⟨d t+1,by have := bound t; omega⟩
  let bad (t) := ({start t,next t} : Finset K).erase (key t)
  have few (t) : (bad t).card ≤ 2 :=
    (card_le_card (erase_subset ..)).trans ((card_insert_le ..).trans (by simp))
  obtain ⟨out,sub,keep,apart⟩ := cut_incidence key ss (by decide : 0 < 2) bad
    (fun _ => notMem_erase _ _) few
  refine ⟨out,sub,keep,?_⟩
  intro i x hx y hy ne
  have avoid := apart i x hx i y hy
  have off : key (i,y) ≠ key (i,x) := fun eq => ne (congrArg Fin.val eq.symm)
  exact ⟨fun eq => avoid (mem_erase.mpr ⟨off,mem_insert.mpr (.inl (Fin.ext eq))⟩),
    fun eq => avoid (mem_erase.mpr ⟨off,mem_insert.mpr (.inr (mem_singleton.mpr (Fin.ext eq)))⟩)⟩

end OnlineReachabilityPreservers.Shore
