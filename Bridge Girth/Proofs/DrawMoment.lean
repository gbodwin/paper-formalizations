import DrawGroup
set_option autoImplicit false
namespace Bridge.Clean.Probability
open scoped Classical
open Dye
variable {W X Y : Type} {ws S : List W} {d t l n i : Nat}

theorem moment {p : List X} {f : X → Prop} (ok : d*count p f ≤ p.length) (n : Nat) :
    total (trials p n) (fun v => d^(count v f)) ≤ 2^n*(trials p n).length := by
  induction n with
  | zero => simp [trials,count,select]
  | succ n ih =>
    let h := total (trials p n) (fun v => d^(count v f))
    have a : total (trials p (n+1)) (fun v => d^(count v f)) ≤
        total p (fun x => h+(d*flag (f x))*h) := by
      rw [trials,over]
      apply mon
      intro x _
      rw [mapped]
      by_cases z : f x
      · have eq : ∀ v : List X, count (x::v) f=count v f+1 := by
          intro v;simp [count,select,z]
        simp only [eq,Nat.pow_succ',scale,flag,ite_eq_left z,Nat.mul_one]
        exact Nat.le_add_left _ _
      have eq : ∀ v : List X, count (x::v) f=count v f := by
        intro v;simp [count,select,z]
      simp only [eq]
      exact Nat.le_add_right _ _
    rw [add,Dye.const] at a
    have e : total p (fun x => d*flag (f x)*h) = h*(d*count p f) := by
      simp only [Nat.mul_comm _ h,scale,flags]
    rw [e] at a
    have z := Nat.mul_le_mul_left h ok
    rw [Nat.mul_comm h p.length] at z
    have k : p.length*h ≤ p.length*(2^n*(trials p n).length) := Nat.mul_le_mul_left _ ih
    apply Nat.le_trans (by omega :
      total (trials p (n+1)) (fun v => d^(count v f)) ≤ 2*(p.length*(2^n*(trials p n).length)))
    rw [population,population,Nat.pow_succ',Nat.pow_succ']
    exact Nat.le_of_eq (by ac_rfl)

theorem tail {p : List X} {f : X → Prop} {loss : Nat} (pos : 0<d)
    (ok : d*count p f ≤ p.length) :
    d^(loss+1)*count (trials p d) (fun v => loss<count v f) ≤
    2^d*(trials p d).length := by
  rw [← flags,← scale]
  apply Nat.le_trans _ (moment ok d)
  apply mon
  intro v _
  by_cases z : loss<count v f
  · simpa [flag,z] using Nat.pow_le_pow_right pos z
  simp [flag,z]
end Bridge.Clean.Probability
