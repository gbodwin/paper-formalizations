import History21
import Tensor21
noncomputable section
open scoped Classical
open Finset
namespace Greedy
variable {V I : Type} [Fintype V] [Fintype I]

def sgn (b : Bool) : ℝ := if b then 1 else -1
theorem sign_sgn (b) : Sign (sgn b) := by cases b <;> simp [sgn,Sign]
def lift (S : System I) : Family I (Bool × I) where
  u := fun i x => sgn x.1 * S.f i x.2
  sign := fun i x => (sign_sgn _).mul (S.bit _ _)
  flip := Equiv.prodCongr (show Bool ≃ Bool from ⟨Bool.not,Bool.not,by intro b;simp,by intro b;simp⟩) (Equiv.refl I)
  odd := by rintro i ⟨b,x⟩; cases b <;> simp [sgn]
  orth := by
    intro i j
    have e (b : Bool) (x : I) : (sgn b*S.f i x)*(sgn b*S.f j x) = S.f i x*S.f j x := by
      cases b <;> simp [sgn]
    rw [dot,E,Fintype.sum_prod_type]
    simp_rw [e,S.orth]
    by_cases h : i=j
    · have hn : (Fintype.card I:ℝ) ≠ 0 := by
        have : Nonempty I := ⟨i⟩
        exact_mod_cast Fintype.card_pos.ne'
      simp [h,Fintype.card_prod]
      exact_mod_cast hn
    · simp [h]

abbrev Vert (I : Type) := Bool × (I × T)
def aux := switch eight (fun j => -rev z8 j) (by
  intro j; unfold rev; split <;> norm_num [Sign])
def weight (i : T) : ℝ := if i=z8 then 3 else 1
def gain (i : I × T) := weight i.2
def h (t u : T) : ℝ := if t=u then -1 else 1
theorem eight_zero (j) : eight.f z8 j = 1 := by simp [eight,four,prodSys,kr,z8,z4,two]
theorem eight_sum (x y : T) :
    (∑ i, weight i * eight.f i x * aux.f i y) = 4*h x y := by
  have hs (i j) : eight.f i j = eight.f j i := by simp [eight,four,prodSys,kr,two,and_comm]
  have e := weighted_sum eight z8 3 (-1) x y eight_zero hs
  refine Eq.trans ?_ (e.trans ?_)
  · apply sum_congr rfl
    intro i _
    by_cases hi : i=z8 <;> simp [weight,aux,switch,rev,hi]
  · by_cases g : x=y <;> norm_num [T,Q,h,g,Fintype.card_prod]

variable {d : ℝ} (B : Block I d)
def left := lift (prodSys B.L eight)
def right := lift (prodSys B.R aux)
def key (x y : Vert I) := sgn x.1 * sgn y.1 * B.H x.2.1 y.2.1
def A (x y : Vert I) := (1 + key B x y * h x.2.2 y.2.2)/2
def Y (x y : Vert I) := 1/2 + 3/8 * key B x y

theorem key_sign (x y : Vert I) : Sign (key B x y) :=
  ((sign_sgn _).mul (sign_sgn _)).mul (B.bit _ _)
theorem graph (x y : Vert I) :
    A B x x = 0 ∧ A B x y = A B y x ∧ (A B x y = 0 ∨ A B x y = 1) ∧
    Y B x y = Y B y x ∧ (Y B x y = 1/8 ∨ Y B x y = 7/8) := by
  have hk : key B x y = key B y x := by unfold key; rw [B.sym,mul_comm (sgn x.1)]
  have hh : h x.2.2 y.2.2 = h y.2.2 x.2.2 := by simp [h,eq_comm]
  refine ⟨?_,by rw [A,A,hk,hh],?_,by rw [Y,Y,hk],?_⟩
  · norm_num [A,key,(sign_sgn _).sq,B.diag,h]
  · rcases key_sign B x y with e|e <;> unfold A h <;> split <;> norm_num [e]
  · rcases key_sign B x y with e|e <;> norm_num [Y,e]

def top (I : Type) [Fintype I] : Finset (I × T) := univ ×ˢ {z8}
theorem top_card : (top I).card = Fintype.card I := by simp [top]
theorem top_mem (i : I × T) : i ∈ top I ↔ i.2=z8 := by rcases i with ⟨i,j⟩; simp [top,eq_comm]
theorem entry (x y : Vert I) (p : I × T) :
    gain p * mode (left B) (right B) p x y =
    sgn x.1 * sgn y.1 * ((B.L.f p.1 x.2.1 * B.R.f p.1 y.2.1) *
      (weight p.2 * eight.f p.2 x.2.2 * aux.f p.2 y.2.2)) := by
  simp only [mode,tile,left,right,lift,prodSys,kr,gain]
  ring

theorem target : input (left B) (right B) gain (4*d) = (8*d) • A B := by
  funext x y
  simp only [input,freq,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,J,tile,unit,entry]
  rw [← mul_sum,product_sum (fun i => B.L.f i x.2.1 * B.R.f i y.2.1)
    (fun j => weight j * eight.f j x.2.2 * aux.f j y.2.2)]
  rw [eight_sum,← tensor,B.val]
  unfold A key
  ring

theorem projected : doneP (left B) (right B) gain (4*d) (top I) = (8*d) • Y B := by
  funext x y
  simp only [doneP,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,J,tile,unit,entry]
  rw [top,sum_product]
  have z (x) : aux.f z8 x = 1 := by simp [aux,switch,rev,eight_zero]
  simp only [sum_singleton,z,eight_zero,weight,ite_true,mul_one]
  rw [← mul_sum,← sum_mul,← tensor,B.val]
  unfold Y key
  ring
end Greedy
