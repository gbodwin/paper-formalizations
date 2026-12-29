import Spanning.ExposureWorld

namespace Spanning.Lower.Exposure
open Finset
variable {P : Type} [DecidableEq P] {k : ℕ}

theorem pair_even (U : Finset P) (size : U.card = 2*k) :
    ∃ f : P → P, ∀ x ∈ U, f x ∈ U ∧ f (f x) = x ∧ x ≠ f x := by
  let e : U ≃ Bool × Fin k := Fintype.equivOfCardEq (by simp [size])
  let g : Bool × Fin k → Bool × Fin k := fun x => (!x.1,x.2)
  let f : P → P := fun x => if m : x ∈ U then (e.symm (g (e ⟨x,m⟩))).val else x
  have atU (x : U) : f x.val = (e.symm (g (e x))).val := by simp [f]
  refine ⟨f,fun x m => ?_⟩
  let y : U := ⟨x,m⟩
  change f y.val ∈ U ∧ f (f y.val) = y.val ∧ y.val ≠ f y.val
  rw [atU y,atU (e.symm _),e.apply_symm_apply]
  refine ⟨Subtype.property _,?_,?_⟩
  · simp [g]
  · intro h
    have z := congrArg e (Subtype.ext h : y = e.symm (g (e y)))
    rw [e.apply_symm_apply] at z
    have bad := congrArg Prod.fst z
    change (e y).1 = !(e y).1 at bad
    cases v : (e y).1 <;> simp [v] at bad

theorem pair_sides {a b : P} (L R : Finset P) (ha : a ∈ L) (hb : b ∈ R)
    (sides : ∀ x, x ∈ R ↔ x ∉ L) (l : L.card = 2*k+1) (r : R.card = 2*k+1) :
    ∃ f : P → P, f a = b ∧ (∀ x, f (f x) = x) ∧ (∀ x, x ≠ f x) ∧
      ∀ x, x ≠ a → x ≠ b → (x ∈ L ↔ f x ∈ L) := by
  obtain ⟨u,hu⟩ := pair_even (L.erase a) (k := k) (by rw [card_erase_of_mem ha,l];omega)
  obtain ⟨v,hv⟩ := pair_even (R.erase b) (k := k) (by rw [card_erase_of_mem hb,r];omega)
  have nb := (sides b).mp hb
  have ab : a ≠ b := ne_of_mem_of_not_mem ha nb
  let f : P → P := fun x => if x = a then b else if x = b then a else if x ∈ L then u x else v x
  have fa : f a = b := by simp [f]
  have fb : f b = a := by simp [f,ab.symm]
  have first (x : P) (m : x ∈ L.erase a) : f x = u x := by
    obtain ⟨d,g⟩ := mem_erase.mp m
    simp [f,d,g,ne_of_mem_of_not_mem g nb]
  have second (x : P) (m : x ∈ R.erase b) : f x = v x := by
    obtain ⟨d,g⟩ := mem_erase.mp m
    have z := (sides x).mp g
    simp [f,d,z,(ne_of_mem_of_not_mem ha z).symm]
  have step (x : P) (xa : x ≠ a) (xb : x ≠ b) :
      f (f x) = x ∧ x ≠ f x ∧ (x ∈ L ↔ f x ∈ L) := by
    by_cases m : x ∈ L
    · have t := mem_erase.mpr ⟨xa,m⟩
      obtain ⟨w,i,n⟩ := hu x t
      rw [first x t,first _ w]
      exact ⟨i,n,iff_of_true m (mem_erase.mp w).2⟩
    · have t := mem_erase.mpr ⟨xb,(sides x).mpr m⟩
      obtain ⟨w,i,n⟩ := hv x t
      rw [second x t,second _ w]
      exact ⟨i,n,iff_of_false m ((sides _).mp (mem_erase.mp w).2)⟩
  refine ⟨f,fa,?_,?_,fun x xa xb => (step x xa xb).2.2⟩
  · intro x
    by_cases xa : x = a
    · rw [xa,fa,fb]
    by_cases xb : x = b
    · rw [xb,fb,fa]
    exact (step x xa xb).1
  · intro x
    by_cases xa : x = a
    · rwa [xa,fa]
    by_cases xb : x = b
    · rw [xb,fb];exact ab.symm
    exact (step x xa xb).2.1

end Spanning.Lower.Exposure
