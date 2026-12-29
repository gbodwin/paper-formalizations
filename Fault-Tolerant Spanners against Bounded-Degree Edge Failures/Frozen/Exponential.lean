prelude
import Coins
namespace Coins
open JointCover Sample
variable {X Z : Type} {xs : List X} {zs : List Z} {p : Z → X → Bool} {b k d : Nat}

def points (zs : List Z) (p : Z → X → Bool) (x : X) :=
  (zs.filter fun z => p z x).length

def score (r : Bool) (zs : List Z) (p : Z → X → Bool) (x : X) :=
  (zs.filter fun z => p z x == r).length

theorem moment (nd : zs.Nodup) (tr : Trials xs zs p b) (r : Bool) :
    mass xs (fun f => 2^score r zs p f)*b^zs.length =
      xs.length*(if r then b+1 else 2*b-1)^zs.length := by
  induction zs with
  | nil => simp [score,mconst]
  | cons z zs ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp nd
    have aux : Trials xs zs p b := by
      intro w hw F h
      exact tr w (List.mem_cons_of_mem _ hw) F (fun f g he =>
        h _ _ fun a ha => he _ (List.mem_cons_of_mem _ ha))
    let W := fun f => 2^score r zs p f
    have hh := tr z List.mem_cons_self W (fun f g he => by
      unfold W score
      rw [List.filter_congr (l := zs) (p := fun a => p a f == r)
        (q := fun a => p a g == r) (fun a ha => by
          simp only [he a (List.mem_cons_of_mem _ ha) (fun h => hn (h ▸ ha))])])
    have recu : mass xs (fun f => 2^score r (z::zs) p f)*b =
        mass xs W * (if r then b+1 else 2*b-1) := by
      cases r with
      | true =>
        have he (f : X) : 2^score true (z::zs) p f = W f + (if p z f then W f else 0) := by
          cases h : p z f <;> simp [score,W,h,Nat.pow_succ,Nat.mul_two]
        simp only [he,mplus,Nat.add_mul,hh,Nat.mul_succ,ite_true]
      | false =>
        have he : mass xs (fun f => 2^score false (z::zs) p f) +
            mass xs (fun f => if p z f then W f else 0) = mass xs W + mass xs W := by
          rw [← mplus,← mplus]
          apply Host.list_congr
          intro f _
          cases h : p z f <;> simp [score,W,h,Nat.pow_succ,Nat.mul_two]
        have h := congrArg (· * b) he
        simp only [Nat.add_mul,hh] at h
        simp only [Bool.false_eq_true,↓reduceIte]
        rw [Nat.mul_sub,Nat.mul_one,← Nat.mul_assoc,Nat.mul_two,Nat.add_mul]
        omega
    rw [List.length_cons,Nat.pow_succ,Nat.mul_comm (b^_),← Nat.mul_assoc,recu,
      Nat.mul_right_comm,show mass xs W * b^zs.length = _ from ih ht aux,
      Nat.pow_succ,Nat.mul_assoc]

theorem boost {n : Nat} (hb : 0 < b) (h : 4*b*k ≤ n) :
    2^(2*k)*(2*b-1)^n ≤ (2*b)^n := by
  let a := 2*b-1
  have e : a+1 = 2*b := by unfold a; omega
  have hl := Rounding.tangent a 1 a
  rw [Nat.mul_one,e] at hl
  have step : 2*a^(2*b) ≤ (2*b)^(2*b) := by
    rw [Nat.two_mul]
    apply Nat.le_trans _ hl
    apply Nat.add_le_add_left
    rw [← e,Nat.pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hm : 2*b*(2*k) ≤ n := by rw [← Nat.mul_assoc,Nat.mul_right_comm 2 b 2]; exact h
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.pow_add,Nat.pow_add,← Nat.mul_assoc,Nat.pow_mul (2*b-1) (2*b),Nat.pow_mul (2*b) (2*b),← Nat.mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left step _) (Nat.pow_le_pow_left (by omega) _)

theorem lower (nd : zs.Nodup) (tr : Trials xs zs p b) (hb : 0 < b)
    (hn : 4*b*k ≤ zs.length) :
    count xs (fun f => points zs p f < k)*2^k ≤ xs.length := by
  have he := moment nd tr false
  simp only [Bool.false_eq_true,↓reduceIte] at he
  have h : count xs (fun f => points zs p f < k) * 2^(zs.length-k) ≤
      mass xs (fun f => 2^score false zs p f) := by
    apply weighted
    intro f _ hf
    have e : points zs p f + score false zs p f = zs.length := by
      clear hn tr nd he hf
      induction zs with
      | nil => rfl
      | cons z zs ih =>
        unfold points score at *
        simp at ih
        cases h : p z f <;> simp [h] <;> omega
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hs := Nat.le_trans (Nat.mul_le_mul_right _ h) (Nat.le_of_eq he)
  have h' := Nat.mul_le_mul_right (2^(2*k)) hs
  have hk := Nat.mul_le_mul_right k (show 1 ≤ 4*b by omega)
  apply Nat.le_of_mul_le_mul_right (c := (2*b)^zs.length) _ (Nat.pow_pos (by omega))
  apply Nat.le_trans _ (Nat.le_trans h' _)
  · rw [Nat.mul_pow]
    have eq : 2^k*2^zs.length = 2^(zs.length-k)*2^(2*k) := by
      rw [← Nat.pow_add,← Nat.pow_add,show k+zs.length = zs.length-k+2*k by omega]
    rw [Nat.mul_assoc,Nat.mul_assoc,← Nat.mul_assoc (2^k),eq]
    exact Nat.le_of_eq (by ac_rfl)
  · rw [Nat.mul_assoc,Nat.mul_comm ((2*b-1)^_)]
    exact Nat.mul_le_mul_left _ (boost hb hn)


theorem few {n t : Nat} (hd : 0 < d) (hn : n ≤ d*t) :
    (2*d+1)^n ≤ 2^t*(2*d)^n := by
  let b := 2*d
  have aux (i : Nat) (hi : i ≤ d) : (b+1)^i*(b-i) ≤ b^i*b := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_assoc]
      have e : (b+1)*(b-(i+1)) ≤ (b-i)*b := by
        have h : b-i = b-(i+1)+1 := by unfold b; omega
        rw [h,Nat.add_mul,Nat.add_mul,Nat.mul_comm b (b-(i+1))]
        omega
      exact Nat.le_trans (Nat.mul_le_mul_left _ e)
        (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (ih (by omega)))
  have step : (b+1)^d ≤ 2*b^d := by
    apply Nat.le_of_mul_le_mul_right _ hd
    have h := aux d (Nat.le_refl _)
    rw [show b-d=d by unfold b; omega] at h
    exact Nat.le_trans h (Nat.le_of_eq (by unfold b; ac_rfl))
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le hn
  apply Nat.le_of_mul_le_mul_right (c := b^s) _ (Nat.pow_pos (by unfold b; omega))
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ b) s))
  unfold b
  rw [← Nat.pow_add,Nat.mul_assoc,← Nat.pow_add,← hs,Nat.pow_mul,Nat.pow_mul,← Nat.mul_pow]
  exact Nat.pow_le_pow_left step _

theorem upper {t : Nat} (nd : zs.Nodup) (tr : Trials xs zs p (2*d))
    (hd : 0 < d) (hn : zs.length ≤ d*t) :
    count xs (fun f => t+k < points zs p f)*2^k ≤ xs.length := by
  have he := moment nd tr true
  simp only [ite_true] at he
  have h : count xs (fun f => t+k < points zs p f) * 2^(t+k) ≤
      mass xs (fun f => 2^score true zs p f) := by
    apply weighted
    intro f _ hf
    apply Nat.pow_le_pow_right (by decide)
    simpa [score,points] using Nat.le_of_lt hf
  have hp : 0 < 2^t*(2*d)^zs.length := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by omega))
  apply Nat.le_of_mul_le_mul_right _ hp
  apply Nat.le_trans _ (Nat.le_trans (Nat.mul_le_mul_right _ h)
    (Nat.le_trans (Nat.le_of_eq he) (Nat.mul_le_mul_left _ (few hd hn))))
  rw [Nat.pow_add]
  exact Nat.le_of_eq (by ac_rfl)
end Coins
