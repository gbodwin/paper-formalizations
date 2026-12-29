import LocalError.Charged
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic

namespace LocalError.Bits
open Finset Bernoulli
variable {Ω : Type} {m n t j q : ℕ}

def width (m : ℕ) := if m ≤ 1 then 0 else (m-1).log2+1

theorem capacity (m : ℕ) : m ≤ 2^width m := by
  unfold width
  split
  · simpa
  have := Nat.lt_log2_self (n := m-1)
  omega

theorem efficient (h : 0 < m) : 2^width m ≤ 2*m := by
  unfold width
  split
  · rw [pow_zero];omega
  rw [pow_succ]
  have := Nat.log2_self_le (n := m-1) (by omega)
  omega

def vector (e : Ω ≃ Fin m) (n : ℕ) : (Fin n → Ω) ≃ Fin (m^n) :=
  (Equiv.arrowCongr (Equiv.refl _) e).trans finFunctionFinEquiv

def tapeCode (n t j : ℕ) : (Fin j → Fin n → Fin t) ≃ Fin ((t^n)^j) :=
  vector finFunctionFinEquiv j

abbrev Word (m : ℕ) := Fin (width m) → Fin 2
abbrev Supply (m q : ℕ) := Fin q → Word m

def wordOf (e : Ω ≃ Fin m) (x : Ω) : Word m :=
  finFunctionFinEquiv.symm ⟨(e x).val,(e x).isLt.trans_le (capacity m)⟩

theorem injective (e : Ω ≃ Fin m) : Function.Injective (wordOf e) := by
  intro x y h
  exact e.injective (Fin.ext (congrArg (Fin.val (n := 2^width m)) (finFunctionFinEquiv.symm.injective h)))

def unpack (e : Ω ≃ Fin m) (z : Word m) : Option Ω :=
  let a := finFunctionFinEquiv z
  if h : a.val < m then some (e.symm ⟨a.val,h⟩) else none

theorem unpack_iff (e : Ω ≃ Fin m) (z : Word m) (x : Ω) :
    unpack e z = some x ↔ z = wordOf e x := by
  constructor
  · unfold unpack
    dsimp only
    split
    · intro h
      rw [← Option.some.inj h]
      apply finFunctionFinEquiv.injective
      rw [wordOf,Equiv.apply_symm_apply]
      apply Fin.ext
      simp
    · simp
  rintro rfl
  simp only [unpack,wordOf,Equiv.apply_symm_apply]
  rw [dite_eq_left (e x).isLt]
  simp

def read (e : Ω ≃ Fin m) : (q : ℕ) → Supply m q → Option Ω × ℕ
  | 0,_ => (none,0)
  | j+1,f =>
    match unpack e (f 0) with
    | some x => (some x,1)
    | none =>
      let r := read e j (Fin.tail f)
      (r.1,r.2+1)

theorem read_le (e : Ω ≃ Fin m) (f : Supply m q) :
    (read e q f).2 ≤ q := by
  induction q with
  | zero => simp [read]
  | succ q ih =>
    rw [read]
    split
    · simp
    · exact Nat.succ_le_succ (ih _)

variable [Fintype Ω]
def usable (e : Ω ≃ Fin m) := univ.image (wordOf e)

theorem decode (e : Ω ≃ Fin m) (f : Supply m q) :
    (read e q f).1.map (wordOf e) = firstLabel (usable e) q f ∧
    (read e q f).2 = draws (usable e) q f := by
  induction q with
  | zero => exact ⟨rfl,rfl⟩
  | succ q ih =>
    rw [read,firstLabel,draws]
    cases h : unpack e (f 0) with
    | some x =>
      have he := (unpack_iff ..).mp h
      have hm : f 0 ∈ usable e := mem_image.mpr ⟨x,mem_univ _,he.symm⟩
      rw [ite_eq_left hm,ite_eq_left hm]; exact ⟨congrArg some he.symm,rfl⟩
    | none =>
      have hm : f 0 ∉ usable e := by
        intro hh
        obtain ⟨x,_,he⟩ := mem_image.mp hh
        rw [(unpack_iff ..).mpr he.symm] at h
        contradiction
      obtain ⟨ha,hb⟩ := ih (Fin.tail f)
      simp [hm,ha,hb,Nat.add_comm]
end LocalError.Bits
