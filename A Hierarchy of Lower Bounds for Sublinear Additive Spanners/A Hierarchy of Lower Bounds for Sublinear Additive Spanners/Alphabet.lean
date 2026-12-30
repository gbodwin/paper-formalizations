import Digits
set_option autoImplicit false
open Modular21 Periodic61 Finset
open scoped Classical
noncomputable section
namespace Radix
variable {l h m k t : ℕ}

theorem allSame (x : Vec h m) (f : Fin t → Vec h m) (hm : 0<m) (ht : t ≤ l)
    (e : ∑ j, word l (f j) h = t*word l x h) (j : Fin t) : f j=x := by
  obtain ⟨a,b⟩ := recover x f hm ht le_rfl e
  let lhs := fun i : Fin h => ∑ k, 2*(x i).val*(f k i).val
  let rhs := fun i : Fin h => ∑ k, ((x i).val^2+(f k i).val^2)
  have w : (∑ i,lhs i) = ∑ i,rhs i := by
    have p (i : Fin h) : lhs i = 2*t*(x i).val^2 := by
      unfold lhs;rw [← mul_sum,b i i.isLt];ring
    simp only [p,rhs,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
      ← mul_sum]
    rw [sum_comm (s:=univ (α:=Fin h)) (t:=univ (α:=Fin t))]
    change 2*t*mass x = t*mass x + ∑ k, mass (f k)
    rw [a];ring
  have le (i : Fin h) (k : Fin t) : 2*(x i).val*(f k i).val ≤ (x i).val^2+(f k i).val^2 := by
    nlinarith [sq_nonneg (((x i).val:ℤ)-(f k i).val)]
  funext i
  by_contra n
  have ne : ((x i).val:ℤ) ≠ ((f j i).val:ℤ) := by
    exact_mod_cast (mt Fin.ext (Ne.symm n))
  have lt : lhs i < rhs i := sum_lt_sum (fun k _ => le i k)
    ⟨j,mem_univ _,by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]⟩
  exact (ne_of_lt (sum_lt_sum (s:=univ) (f:=lhs) (g:=rhs)
    (fun i _ => sum_le_sum fun k _ => le i k) ⟨i,mem_univ _,lt⟩)) w

theorem price (hl : 2 ≤ l) (u : (l+2)^(2*h+3) ≤ m) (x : Vec h m) :
    l*word l x h ≤ m^(h+3) := by
  have hm : 0<m := lt_of_lt_of_le (by positivity) u
  have a : h+2 ≤ (l+2)^(h+2) := (Nat.lt_pow_self (by omega : 1<l+2)).le
  have c : l*(l+1)^h*(h+2) ≤ m := by
    apply le_trans _ u
    rw [show 2*h+3=1+h+(h+2) by omega,pow_add,pow_add,pow_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)) a
  calc
    _ ≤ l*(((l+1)*m)^h*((h+2)*m^2)) := Nat.mul_le_mul_left l (bounds x hm l h).2.le
    _ = l*(l+1)^h*(h+2)*(m^h*m^2) := by rw [mul_pow];ring
    _ ≤ m*(m^h*m^2) := Nat.mul_le_mul_right _ c
    _ = _ := by ring

def dense (hl : 2 ≤ l) (u : (l+2)^(2*h+3) ≤ m) : Alphabet l where
  modulus := m^(h+3)
  letter a := ∃ x : Vec h m, a=word l x h
  positive _ p := by
    obtain ⟨x,rfl⟩ := p
    exact (bounds x (lt_of_lt_of_le (by positivity) u) _ _).1
  bound _ p := by obtain ⟨x,rfl⟩ := p;exact price hl u x
  free _ p s g v w := by
    obtain ⟨x,rfl⟩ := p
    have hm : 0<m := lt_of_lt_of_le (by positivity) u
    choose f z using fun i : Fin s.length => v (s.get i) (List.get_mem ..)
    have e : (∑ j, word l (f j) h) = s.length*word l x h := by
      calc
        _ = ∑ j, s.get j := sum_congr rfl fun i _ => (z i).symm
        _ = _ := by rw [← List.sum_ofFn,List.ofFn_get,w,g]
    intro a t
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp t
    rw [z,allSame x f hm g.le e i]

theorem count (hl : 2 ≤ l) (u : (l+2)^(2*h+3) ≤ m) :
    Fintype.card (Label (dense hl u))=m^h := by
  have hm : 0<m := lt_of_lt_of_le (by positivity) u
  let f : Vec h m → Label (dense hl u) := fun x =>
    ⟨⟨word l x h, Nat.lt_succ_of_le (le_trans (Nat.le_mul_of_pos_left _ (by omega : 0<l))
      (price hl u x))⟩,x,rfl⟩
  have bij : Function.Bijective f := by
    constructor
    · intro x y g
      have z : word l x h=word l y h := congrArg (fun a => a.val.val) g
      exact allSame (l:=l) y (fun _ : Fin 1 => x) hm (by omega) (by simp [z]) 0
    intro y
    obtain ⟨x,hx⟩ := y.property
    exact ⟨x,Subtype.ext (Fin.ext hx.symm)⟩
  rw [← Fintype.card_congr (Equiv.ofBijective f bij)]
  simp [Vec]
end Radix
end
