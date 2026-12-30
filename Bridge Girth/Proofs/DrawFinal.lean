import DrawMoment
set_option autoImplicit false
namespace Bridge.Clean.Probability
open scoped Classical
open Dye
variable {W X Y : Type} {ws S : List W} {d t l n i : Nat}

noncomputable def experiment (ws : List W) (t l : Nat) := trials (draw ws (t*l)) ws.length
def failure (ws : List W) (t l loss : Nat) (v : List (List W)) :=
  ∃ s∈select (sublists ws) (fun s => 16*s.length≤ws.length), loss<count v (fails s t l)

theorem lemma57 {a : Nat} (nd : ws.Nodup) (len : ws.length=d)
    (room : 2*(t*l)≤d) (cost : d*t≤8^l) (pa : 0<a) (big : 8^a≤d) :
    let U := experiment ws t l
    0<U.length ∧ 2^d * count U (failure ws t l (d/a)) ≤ U.length := by
  subst d
  let M := select (sublists ws) (fun s => 16*s.length≤ws.length)
  let U := experiment ws t l
  have p : 0<ws.length := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) big
  have s : M.length ≤ 2^ws.length := by
    rw [← enumLen]
    exact sub.length_le
  have e : 8^ws.length ≤ ws.length^(ws.length/a+1) := by
    have h := Nat.pow_lt_pow_right (by decide : 1<8) (Nat.lt_mul_div_succ ws.length pa)
    rw [Nat.pow_mul] at h
    exact Nat.le_trans (Nat.le_of_lt h) (Nat.pow_le_pow_left big _)
  constructor
  · unfold experiment
    rw [population,number]
    exact Nat.pow_pos (pos (by omega))
  have w := union (u:=U) M (fun S v => ws.length/a<count v (fails S t l))
  have f : ws.length^(ws.length/a+1)*count U (failure ws t l (ws.length/a)) ≤
      2^ws.length*(2^ws.length*U.length) := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ w)
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ s)
    rw [← scale,← Dye.const M]
    exact mon (fun S m => tail p (group nd rfl (sel.mp m).2 room cost))
  have h := Nat.le_trans (Nat.mul_le_mul_right _ e) f
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<4) (n:=ws.length))
  rw [← Nat.mul_assoc,← Nat.mul_pow]
  rw [← Nat.mul_assoc,← Nat.mul_pow] at h
  exact h

theorem scale57 {a : Nat} (nd : ws.Nodup) (len : ws.length=d) (pa : 0<a) (big : 8^a≤d) :
    let l := d.log2+1
    let t := d/(2*l)
    let U := experiment ws t l
    0<U.length ∧ 2^d * count U (failure ws t l (d/a)) ≤ U.length := by
  let l := d.log2+1
  let t := d/(2*l)
  have fit : 2*(t*l)≤d := by
    rw [Nat.mul_comm t,← Nat.mul_assoc]
    exact Nat.mul_div_le _ _
  have b : d≤2^l := Nat.le_of_lt Nat.lt_log2_self
  have u : d*t≤8^l := by
    apply Nat.le_trans (Nat.mul_le_mul b (Nat.le_trans (Nat.div_le_self _ _) b))
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by decide) l
  exact lemma57 nd len fit u pa big
end Bridge.Clean.Probability
