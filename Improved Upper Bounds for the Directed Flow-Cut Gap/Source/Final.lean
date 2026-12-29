import Source.Peak
noncomputable section
namespace Directed.Source
open Finset

def Restricted {V : Type} [Fintype V] (p w : V → ℝ) :=
  p = (fun _ => 1) ∧ ∃ k : ℝ, 0 < k ∧ k ≤ 1 ∧ 1 ≤ (Fintype.card V:ℝ)*k ∧ w = fun _ => k

def AtOrder (flag : Bool) (c : ℝ) : Prop :=
  ∃ A, Mild A ∧ ∃ N, ∀ (V : Type) [Fintype V] (G : V → V → Prop) (p w : V → ℝ),
    N ≤ Fintype.card V → (∀ x, 0 ≤ p x) → (∀ x, 0 ≤ w x) →
    (flag = true → Restricted p w) → ∀ t : ℕ, (∑ x, w x) ≤ 2^t →
    ∃ X : Finset V, Cuts G w X ∧ ∑ x ∈ X, p x ≤ bill p w * (A (Fintype.card V)*tier c t)

theorem monotone_rate {flag : Bool} {c : ℝ} (h : AtOrder flag c) :
    ∃ A, Mild A ∧ ∀ (n : ℕ) (V : Type) [Fintype V] (G : V → V → Prop) (p w : V → ℝ),
      Fintype.card V ≤ n → (∀ x, 0 ≤ p x) → (∀ x, 0 ≤ w x) →
      (flag = true → Restricted p w) → ∀ t : ℕ, (∑ x, w x) ≤ 2^t →
      ∃ X : Finset V, Cuts G w X ∧ ∑ x ∈ X, p x ≤ bill p w * (A n * tier c t) := by
  obtain ⟨A,a,N,f⟩ := h
  have u (n : ℕ) (_ : 6 ≤ n) : n ≤ n^3 := Nat.le_self_pow (by decide) _
  have z : 1 ≤ (N:ℝ)+1 := by simp
  refine ⟨_,grow (peaks a) z (fun n => le_refl n) u,?_⟩
  intro n V _ G p w hn hp hw b t y
  have nn : 0 ≤ bill p w := sum_nonneg (fun x _ => mul_nonneg (hp x) (hw x))
  obtain ⟨r,q⟩ := dominate A hn
  have l := tier_one c t
  by_cases e : N ≤ Fintype.card V
  · obtain ⟨X,s,g⟩ := f V G p w e hp hw b t y
    refine ⟨X,s,g.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by linarith)) nn)⟩
    exact q.trans (le_mul_of_one_le_left (by linarith) z)
  obtain ⟨X,s,g⟩ := finite_order G hp hw
  refine ⟨X,s,g.trans (mul_le_mul_of_nonneg_left ?_ nn)⟩
  have p0 : (Fintype.card V:ℝ) ≤ N := by exact_mod_cast (by omega : Fintype.card V ≤ N)
  rw [mul_assoc]
  exact (by linarith : (Fintype.card V:ℝ) ≤ (N:ℝ)+1).trans
    (le_mul_of_one_le_right (by linarith) (one_le_mul_of_one_le_of_one_le r l))

theorem generalize_uniform {c : ℝ} (h : AtOrder true c) : Rate VertexBound c := by
  apply theorem4
  obtain ⟨A,a,s⟩ := monotone_rate h
  refine ⟨A,a,0,?_⟩
  intro n _ t V _ G k hn p q u y
  obtain ⟨X,x,r⟩ := s n V G (fun _ => 1) (fun _ => k) hn (fun _ => zero_le_one)
    (fun _ => p.le) (fun _ => ⟨rfl,k,p,q,u,rfl⟩) t (by simpa using y)
  exact ⟨X,x,by simpa [bill] using r⟩

theorem reduce_exponent {c : ℝ} (hc : 0 ≤ c) (h : AtOrder false c) :
    OrderRate (c/(1+c)) := by
  apply theorem3 hc
  obtain ⟨A,a,s⟩ := monotone_rate h
  exact ⟨A,a,0,fun n _ t V _ G p w hn hp hw => s n V G p w hn hp hw (by simp) t⟩

theorem both {c : ℝ} (hc : 0 ≤ c) (h : AtOrder true c) : OrderRate (c/(1+c)) :=
  theorem3 hc (generalize_uniform h)
end Directed.Source
