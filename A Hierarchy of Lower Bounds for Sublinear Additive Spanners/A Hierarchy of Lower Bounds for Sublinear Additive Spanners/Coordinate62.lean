import Alphabet
import Shortcuts61
import Hierarchy.Hesse
set_option autoImplicit false
open Modular21 Periodic61 Hierarchy Hierarchy.Shortcut Fintype
open scoped Classical
noncomputable section
namespace Cyl
variable {l h m k t n : ℕ} (F : Alphabet l)

open Radix Finset
def volume (h : ℕ) := h^2+3*h+2

theorem fits (u : l+1≤m) (v : h+2≤m) (x : Vec h (m^h)) :
    l*word l x h ≤ m^volume h := by
  have hm : 0<m := by omega
  calc
    _ ≤ l*(((l+1)*(m^h))^h*((h+2)*(m^h)^2)) :=
      Nat.mul_le_mul_left l (bounds x (by positivity) l h).2.le
    _ ≤ m*((m*(m^h))^h*(m*(m^h)^2)) := by gcongr;omega
    _ = _ := by
      rw [mul_pow,← pow_mul,← pow_mul,← pow_add,← pow_succ',← pow_add,← pow_succ']
      congr 1
      unfold volume
      ring

def wide (u : l+1≤m) (v : h+2≤m) : Alphabet l where
  modulus := m^volume h
  letter a := ∃ x : Vec h (m^h), a=word l x h
  positive _ p := by
    obtain ⟨x,rfl⟩ := p
    exact (bounds x (Nat.pow_pos (by omega : 0<m)) _ _).1
  bound _ p := by obtain ⟨x,rfl⟩ := p;exact fits u v x
  free _ p s g v w := by
    obtain ⟨x,rfl⟩ := p
    have hm : 0<m^h := Nat.pow_pos (by omega : 0<m)
    choose f z using fun i : Fin s.length => v (s.get i) (List.get_mem ..)
    have e : (∑ j, word l (f j) h) = s.length*word l x h := by
      calc
        _ = ∑ j, s.get j := sum_congr rfl fun i _ => (z i).symm
        _ = _ := by rw [← List.sum_ofFn,List.ofFn_get,w,g]
    intro a t
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp t
    rw [z,allSame x f hm g.le e i]

theorem letters (hl : 2 ≤ l) (u : l+1≤m) (v : h+2≤m) :
    Fintype.card (Label (wide u v))=m^(h^2) := by
  have hm : 0<m^h := Nat.pow_pos (by omega : 0<m)
  let f : Vec h (m^h) → Label (wide u v) := fun x =>
    ⟨⟨word l x h, Nat.lt_succ_of_le (le_trans (Nat.le_mul_of_pos_left _ (by omega : 0<l))
      (fits u v x))⟩,x,rfl⟩
  have bij : Function.Bijective f := by
    constructor
    · intro x y g
      have z : word l x h=word l y h := congrArg (fun a => a.val.val) g
      exact allSame (l:=l) y (fun _ : Fin 1 => x) hm (by omega) (by simp [z]) 0
    intro y
    obtain ⟨x,hx⟩ := y.property
    exact ⟨x,Subtype.ext (Fin.ext hx.symm)⟩
  rw [← Fintype.card_congr (Equiv.ofBijective f bij)]
  simp [Vec,← pow_mul,pow_two]
end Cyl
end
