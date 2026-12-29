import Unlayered.Primitive

namespace Unlayered.Chain
open Finset
noncomputable section

theorem step_spec {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ steps n) :
    (1 ≤ p.1 ∧ p.1 ≤ n) ∧ (1 ≤ p.2 ∧ p.2 ≤ n) ∧ p.1.Coprime p.2 ∧ n ≤ 8*p.2 := by
  classical
  simpa only [steps,mem_filter,box,mem_product,mem_Icc,good,and_assoc] using hp

def code (n : ℕ) (p : ℕ × ℕ) := 4*n^2*p.1/p.2

theorem code_gap {n : ℕ} {p q : ℕ × ℕ} (hp : p ∈ steps n) (hq : q ∈ steps n)
    (h : p.1*q.2 < q.1*p.2) : code n p + 4 ≤ code n q := by
  have hv := (step_spec hp).2.1
  have hw := (step_spec hq).2.1
  have hs := Nat.mul_le_mul hv.2 hw.2
  have hc : code n p * p.2 ≤ 4*n^2*p.1 := Nat.div_mul_le_self ..
  apply (Nat.le_div_iff_mul_le hw.1).mpr
  apply Nat.le_of_mul_le_mul_right _ hv.1
  have h' : p.1*q.2+1 ≤ q.1*p.2 := h
  linarith only [Nat.mul_le_mul_left (4*n^2) h', Nat.mul_le_mul_right q.2 hc, hs]

theorem code_order {n : ℕ} {p q : ℕ × ℕ} (hp : p ∈ steps n) (hq : q ∈ steps n)
    (h : code n p ≤ code n q) : p.1*q.2 ≤ q.1*p.2 := by
  by_contra! hn
  have := code_gap hq hp hn
  omega

theorem code_inj (n : ℕ) : Set.InjOn (code n) (steps n) := by
  intro p hp q hq h
  have he := le_antisymm (code_order hp hq h.le) (code_order hq hp h.ge)
  obtain ⟨_,hv,hc,_⟩ := step_spec hp
  obtain ⟨_,hw,hd,_⟩ := step_spec hq
  have h₁ : p.2 ∣ q.2 := hc.symm.dvd_of_dvd_mul_left (he.symm ▸ dvd_mul_left p.2 q.1)
  have h₂ : q.2 ∣ p.2 := hd.symm.dvd_of_dvd_mul_left (he ▸ dvd_mul_left q.2 p.1)
  have eq := Nat.dvd_antisymm h₁ h₂
  rw [eq] at he
  exact Prod.ext (Nat.eq_of_mul_eq_mul_right hw.1 he) eq

def codes (n : ℕ) := (steps n).image (code n)
theorem enough {n k : ℕ} (h : 8*k ≤ n^2) : k ≤ (codes n).card := by
  rw [codes,card_image_of_injOn (code_inj n)]
  have := large n
  omega

def ranked (n i : ℕ) := if h : i < (codes n).card then
    (codes n).orderEmbOfFin rfl ⟨i,h⟩ else 0

theorem actual {n i : ℕ} (h : i < (codes n).card) :
    ∃ p ∈ steps n, code n p = ranked n i := by
  unfold ranked
  rw [dite_eq_left h]
  exact mem_image.mp (orderEmbOfFin_mem _ _ _)

def select (n i : ℕ) := if h : i < (codes n).card then (actual h).choose else (0,0)
theorem selected {n i : ℕ} (h : i < (codes n).card) :
    select n i ∈ steps n ∧ code n (select n i) = ranked n i := by
  rw [select,dite_eq_left h]; exact (actual h).choose_spec

theorem next {n i : ℕ} (h : i+1 < (codes n).card) : ranked n i + 4 ≤ ranked n (i+1) := by
  have hi : i < (codes n).card := by omega
  have ht : ranked n i < ranked n (i+1) := by
    simp only [ranked,dite_eq_left hi,dite_eq_left h]
    exact (orderEmbOfFin _ _).strictMono (show (⟨i,hi⟩ : Fin (codes n).card) < ⟨i+1,h⟩ from Nat.lt_succ_self i)
  obtain ⟨hp,he⟩ := selected hi
  obtain ⟨hq,hf⟩ := selected h
  rw [← he,← hf] at ht ⊢
  have hl := code_order hp hq ht.le
  refine code_gap hp hq (lt_of_le_of_ne hl ?_)
  intro eq
  obtain ⟨_,_,hc,_⟩ := step_spec hp
  obtain ⟨_,hv,hd,_⟩ := step_spec hq
  have h₁ : (select n i).2 ∣ (select n (i+1)).2 :=
    hc.symm.dvd_of_dvd_mul_left (eq.symm ▸ dvd_mul_left _ _)
  have h₂ : (select n (i+1)).2 ∣ (select n i).2 :=
    hd.symm.dvd_of_dvd_mul_left (eq ▸ dvd_mul_left _ _)
  have h₃ := Nat.dvd_antisymm h₁ h₂
  rw [h₃] at eq
  have heq : select n i = select n (i+1) := Prod.ext (Nat.eq_of_mul_eq_mul_right hv.1 eq) h₃
  rw [heq] at ht
  exact lt_irrefl _ ht

theorem distance {n i j : ℕ} (h : j < (codes n).card) (hl : i ≤ j) :
    ranked n i + 4*j ≤ ranked n j + 4*i := by
  induction j,hl using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    have := next h
    have := ih (by omega)
    omega

end
end Unlayered.Chain
