import TokenProof.Clones
open Finset
open scoped Classical
namespace TokenProof
noncomputable section
variable {Y Q : Type} [Fintype Q] [Fintype Y]

lemma scale {c y h : ℕ} (hy : 0 < y) (hh : 0 < h) (big : 2*y*h^2 ≤ c) :
    ∃ d : ℕ, 0 < d ∧ 2*y*(h*(h*d)) ≤ c ∧ c ≤ 4*y*h*(h*d) := by
  let b := 2*y*h^2
  have hb : 0 < b := by unfold b; positivity
  have hd : 0 < c/b := Nat.div_pos big hb
  refine ⟨c/b,hd,?_,?_⟩
  · exact le_trans (le_of_eq (by unfold b; ring)) (Nat.div_mul_le_self c b)
  · have up := Nat.lt_div_mul_add (a := c) hb
    have l := Nat.le_mul_of_pos_left b hd
    calc
      _ ≤ 2*(c/b*b) := by omega
      _ = _ := by unfold b; ring

theorem arrange (endpt : Q × Bool → Y) {h : ℕ} (hh : 0 < h) (hy : 0 < Fintype.card Y) :
    ∃ (P : Finset Q) (S : Type) (_ : Fintype S) (a : ℕ) (f : P × Bool → S) (g : S → Y),
      0 < a ∧ (∀ x : P × Bool, g (f x) = endpt (x.1.val,x.2)) ∧ regular a h f ∧
      Fintype.card Q ≤ 2*P.card ∧
      min (Fintype.card Y) (Fintype.card Q) ≤ Fintype.card S ∧
      Fintype.card S ≤ 8*Fintype.card Y*h^2 := by
  let c := Fintype.card Q
  let y := Fintype.card Y
  by_cases big : 2*y*h^2 ≤ c
  · obtain ⟨d,hd,lo,hi⟩ := scale hy hh big
    obtain ⟨P,cnt,left⟩ := prune endpt (h*(h*d))
    obtain ⟨S,inst,f,g,eq,reg⟩ := clones _ hh hd left
    have pos := Nat.mul_pos hh hd
    change c ≤ P.card + y*(h*(h*d)) at cnt
    have ll : 2*(y*(h*(h*d))) ≤ c := by rw [← mul_assoc]; exact lo
    obtain ⟨p,q⟩ := degree_sum hh reg
    rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_bool] at p q
    change c ≤ 4*y*h*(h*d) at hi
    have card : P.card ≤ c := card_le_univ _
    refine ⟨P,S,inst,h*d,f,g,pos,eq,reg,by omega,?_,?_⟩
    · have e : y*(h*d) ≤ y*(h*(h*d)) := Nat.mul_le_mul_left y (Nat.le_mul_of_pos_left _ hh)
      exact le_trans (min_le_left ..) (Nat.le_of_mul_le_mul_right
        (by omega : y*(h*d) ≤ Fintype.card S*(h*d)) pos)
    · have u : h ≤ h^2 := by simpa using Nat.pow_le_pow_right hh (by decide : 1 ≤ 2)
      apply Nat.le_of_mul_le_mul_right _ pos
      calc
        _ ≤ 2*(4*y*h*(h*d)) := by omega
        _ = 8*y*h*(h*d) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ u)
  let P : Finset Q := univ
  have cp : P.card = c := card_univ
  refine ⟨P,P × Bool,inferInstance,1,id,(fun x => endpt (x.1.val,x.2)),by decide,
    fun _ => rfl,?_,?_,?_,?_⟩
  · intro e
    have s : fib id e = {e} := by ext; simp
    rw [s,card_singleton]
    exact ⟨le_rfl,by omega⟩
  · change c ≤ _; omega
  · rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_bool,cp]
    exact le_trans (min_le_right ..) (by change c ≤ c*2; omega)
  · rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_bool,cp]
    change c*2 ≤ 8*y*h^2
    linarith
end
end TokenProof
