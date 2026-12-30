import Paired36
set_option autoImplicit false
open Hierarchy Hierarchy.Upper
namespace Uniform36
variable {V : Type} {G S : Graph V} {R n h i j d : ℕ} {f : ℕ → V} {p : ℕ → ℕ}

structure Fail (S : Graph V) (f : ℕ → V) (d h : ℕ) (p : ℕ → ℕ) : Prop where
  lt : ∀ i ≤ 2*h, p i < d
  good : ∀ i ≤ 2*h, Near S (f 0) (f (p i)) (p i+6*i)
  bad : ∀ i ≤ 2*h, ¬Near S (f 0) (f (p i+1)) (p i+1+6*i)
  mono : ∀ i j, i ≤ j → j ≤ 2*h → p i ≤ p j

theorem failures (bad : ¬ Near S (f 0) (f d) (d+12*h)) : ∃ p, Fail S f d h p := by
  classical
  have ex (i : ℕ) : ∃ t, i ≤ 2*h → ¬ Near S (f 0) (f t) (t+6*i) :=
    ⟨d,fun l u => bad (u.weaken (by omega))⟩
  let q := fun i => Nat.find (ex i)
  have b (i) (l : i ≤ 2*h) : ¬ Near S (f 0) (f (q i)) (q i+6*i) := Nat.find_spec (ex i) l
  have a (i) (l : i ≤ 2*h) : 0 < q i := by
    by_contra! z
    have v := b i l
    rw [show q i = 0 by omega] at v
    exact v ((Near.refl _ _).weaken (by omega))
  refine ⟨fun i => q i-1,?_,?_,?_,?_⟩
  · intro i l
    have t : q i ≤ d := Nat.find_min' (ex i) (fun r u => bad (u.weaken (by omega)))
    have := a i l
    change q i-1 < d
    omega
  · intro i l
    have v := a i l
    by_contra t
    exact Nat.find_min (ex i) (show q i-1 < q i by omega) (fun _ => t)
  · intro i l
    simp only [Nat.sub_add_cancel (a i l)]
    exact b i l
  · intro i j ij jh
    have u : q i ≤ q j := Nat.find_min' (ex i) (fun _ g => b j jh (g.weaken (by omega)))
    exact Nat.sub_le_sub_right u 1

theorem tally (s : Fail S f d h p)
    (b : ∀ i < h, 3*h ≤ (p (i+1)-p i)+(p (i+h+1)-p (i+h))+13) :
    3*h*h ≤ d+13*h := by
  have a (k : ℕ) (l : k ≤ h) : p 0+p h+3*h*k ≤ p k+p (k+h)+13*k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have g := b k l
      have := s.mono k (k+1) (by omega) (by omega)
      have := s.mono (k+h) (k+h+1) (by omega) (by omega)
      rw [Nat.mul_succ,show k+1+h=k+h+1 by omega]
      have := ih (by omega)
      omega
  have := a h le_rfl
  have := s.lt (h+h) (by omega)
  omega

namespace Free
variable (T : Free G S 2 R)
theorem gap (w : ∀ k, k < d → G.adj (f k) (f (k+1))) (s : Fail S f d h p)
    (ih : i < 2*h) :
    Access S (T.centers 2) (p (i+1)-p i+6) (f (p i)) := by
  have u := s.mono i (i+1) (by omega) ih
  have v := s.lt (i+1) ih
  have t := piece f w (show p i ≤ p (i+1)+1 by omega) v
  rcases T.probe (by decide) _ _ _ _ t le_rfl with z|⟨a,_⟩
  · exact False.elim (s.bad (i+1) ih (((s.good i (by omega)).trans z).weaken (by omega)))
  exact a.more (by omega)

include T in
theorem inside (hr : 100000 ≤ R) (hi : d ≤ 2*R^2)
    (w : ∀ k, k < d → G.adj (f k) (f (k+1))) (s : Fail S f d h p)
    (bad : ∀ e, Near S (f 0) (f d) (d+e) → 8*d < R*e)
    (hh : 6*h+100 ≤ 5*R) (ih : i < h) :
    p (i+h)+1-p i ≤ R^2 := by
  have l := s.lt i (by omega)
  have r := s.lt (i+h) (by omega)
  by_contra! t
  obtain ⟨a,u,c⟩ := T.tangent hr (piece f w (Nat.zero_le _) l) (by omega)
  obtain ⟨b,v,g⟩ := T.tangent hr (piece f w r.le le_rfl) (by omega)
  have small : 6*i < a := by
    by_contra! q
    exact s.bad i (by omega) (u.weaken (by omega))
  have big := bad (6*(i+h)+b) (((s.good (i+h) (by omega)).trans v).weaken (by omega))
  have sum : (p i+1-0)+(d-p (i+h))+R^2 ≤ d+1 := by omega
  linarith only [sum,big,c,g,Nat.mul_le_mul_left R small,Nat.mul_le_mul_left R hh,hr]
end Free
end Uniform36
