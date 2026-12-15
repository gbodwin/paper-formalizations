import OnlineReachabilityPreservers.CoveFlat

/-! A threshold keeps the same prefix length in at most p rows.
Truncate the length sum at a doubling sequence of heights. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Crest
open Finset
variable {J : Type*} [Fintype J] {p c a u : ℕ}

def above (f : J → ℕ) (h : ℕ) := univ.filter fun j => h ≤ f j
def area (p : ℕ) (f : J → ℕ) (h : ℕ) := min p (above f h).card * h
def volume (f : J → ℕ) (h : ℕ) := ∑ j, min (f j) h

theorem layer (f : J → ℕ) (t : ℕ) :
    volume f (2*t+1) ≤ volume f t + (above f (t+1)).card * (t+1) := by
  have cost : (above f (t+1)).card * (t+1) = ∑ j, if t+1 ≤ f j then t+1 else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul]; rfl
  unfold volume
  rw [cost,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  split <;> omega

theorem volume_le (f : J → ℕ) (t : ℕ) : volume f t ≤ Fintype.card J * t := by
  simpa [volume] using sum_le_sum (s := univ) (fun j _ => min_le_right (f j) t)

theorem doubling (f : J → ℕ) (slots : Fintype.card J ≤ c*p)
    (best : ∀ h, area p f h ≤ u) (a d : ℕ) :
    volume f (2^d*(a+1)-1) ≤ Fintype.card J*a + (2*c+d)*u := by
  induction d with
  | zero => simpa using (volume_le f a).trans (Nat.le_add_right _ (2*c*u))
  | succ d ih =>
    let t := 2^d*(a+1)-1
    have pos : 0 < 2^d*(a+1) := by positivity
    have eq : 2^(d+1)*(a+1)-1 = 2*t+1 := by
      rw [pow_succ,mul_comm (2^d),mul_assoc]
      unfold t
      omega
    rw [eq]
    have h := best (t+1)
    unfold area at h
    rcases le_total (above f (t+1)).card p with few|many
    · rw [min_eq_right few] at h
      refine (layer f t).trans ((Nat.add_le_add ih h).trans ?_)
      rw [← add_assoc (2*c) d 1,Nat.add_mul (2*c+d) 1,one_mul]
      omega
    rw [min_eq_left many] at h
    calc
      _ ≤ Fintype.card J * (2*t+1) := volume_le f _
      _ ≤ c*p*(2*(t+1)) := Nat.mul_le_mul slots (by omega)
      _ = (2*c)*(p*(t+1)) := by ring
      _ ≤ (2*c+d.succ)*u := Nat.mul_le_mul (by omega) h
      _ ≤ _ := Nat.le_add_left _ _

end OnlineReachabilityPreservers.Crest
