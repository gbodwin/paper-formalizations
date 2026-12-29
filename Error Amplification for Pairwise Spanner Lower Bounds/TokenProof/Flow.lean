import TokenProof.Spread
open Finset
open scoped Classical
namespace TokenProof
noncomputable section

def load (h : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => load h n + (load h n + h - 1)/h

lemma grow {h : ℕ} (hp : 0 < h) (n : ℕ) :
    (h+1)*load h n ≤ h*load h (n+1) ∧
    h*(load h (n+1)+h) ≤ (h+1)*(load h n+h) := by
  have hi := Nat.div_mul_le_self (load h n+h-1) h
  have lo := Nat.lt_div_mul_add (a := load h n+h-1) hp
  have e : load h n+h-1+1 = load h n+h := by omega
  rw [load]
  constructor <;> nlinarith

lemma growth {h : ℕ} (hp : 0 < h) (n : ℕ) :
    (load h n + h)*h^n ≤ (h+1)^(n+1) := by
  induction n with
  | zero => simp [load,add_comm]
  | succ n ih =>
    calc
      _ = h*(load h (n+1)+h)*h^n := by ring
      _ ≤ (h+1)*(load h n+h)*h^n := Nat.mul_le_mul_right _ (grow hp n).2
      _ ≤ _ := by rw [mul_assoc,pow_succ' (h+1) (n+1)]; exact Nat.mul_le_mul_left _ ih

lemma doubling (n : ℕ) : load 1 n = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [load,ih,pow_succ,mul_two]

lemma mono {h : ℕ} : Monotone (load h) :=
  monotone_nat_of_le_succ fun n => by rw [load]; exact Nat.le_add_right ..

def Band (a h d : ℕ) := a ≤ d ∧ h*d ≤ (h+1)*a

lemma factor {a h d : ℕ} (hp : 0 < h) (b : Band a h d) (n : ℕ) :
    load h n*d ≤ load h (n+1)*a := by
  apply Nat.le_of_mul_le_mul_left _ hp
  calc
    _ = load h n*(h*d) := by ring
    _ ≤ load h n*((h+1)*a) := Nat.mul_le_mul_left _ b.2
    _ = ((h+1)*load h n)*a := by ring
    _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right a (grow hp n).1

variable {X U E : Type} [Fintype X] [Fintype E] {a h : ℕ}
def regular (a h : ℕ) (g : E → U) := ∀ u, Band a h (fib g u).card

def Stock (a h l r : ℕ) (f : X → U) := ∀ u, load h l*a ≤ (fib f u).card ∧
    (fib f u).card ≤ load h r*a

def Split (g : E → U) (b : X → E) := ∀ e e', g e = g e' →
    (fib b e).card ≤ (fib b e').card + 1

theorem one {l r : ℕ} (hp : 0 < h) (ap : 0 < a) {f : X → U} {g w : E → U}
    (source : regular a h g) (target : regular a h w)
    (stock : Stock a h (l+1) r f) :
    ∃ b : X → E, g ∘ b = f ∧ Split g b ∧
      (∀ e, load h l ≤ (fib b e).card ∧ (fib b e).card ≤ load h r) ∧
      Stock a h l (r+1) (w ∘ b) := by
  have pos (u) := ap.trans_le (source u).1
  obtain ⟨b,eq,bound⟩ := split f g pos
  have mass (e) : load h l ≤ (fib b e).card ∧ (fib b e).card ≤ load h r := by
    let d := (fib g (g e)).card
    have hi := (stock (g e)).2.trans (Nat.mul_le_mul_left (load h r) (source (g e)).1)
    have lo := (factor hp (source (g e)) l).trans (stock (g e)).1
    have t := (bound e).2
    rw [Nat.succ_mul] at t
    have u := (bound e).1
    constructor
    · by_contra! bad
      have := Nat.mul_le_mul_right d bad
      rw [Nat.succ_mul] at this
      unfold d at this; omega
    · by_contra! bad
      have := Nat.mul_le_mul_right d bad
      rw [Nat.succ_mul] at this
      unfold d at this; omega
  refine ⟨b,eq,?_,mass,?_⟩
  · intro e e' he
    have u := (bound e).1
    rw [he] at u
    have v := (bound e').2
    by_contra! bad
    have t := Nat.mul_le_mul_right (fib g (g e')).card bad
    rw [Nat.succ_mul] at t
    omega
  intro y
  rw [← comp]
  have lo := sum_le_sum (s := fib w y) fun e _ => (mass e).1
  have hi := sum_le_sum (s := fib w y) fun e _ => (mass e).2
  rw [sum_const,smul_eq_mul,mul_comm] at lo hi
  exact ⟨(Nat.mul_le_mul_left _ (target y).1).trans lo,hi.trans (factor hp (target y) r)⟩
end
end TokenProof
