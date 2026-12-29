import Weak.Exact
namespace Directed.LDD
open Finset
variable {E : Type} [Fintype E] [DecidableEq E] {A : Finset E → Prop}
    {b : E → ℚ} {N : ℕ} {pick : (E → ℚ) → Finset E}

def Oracle (A : Finset E → Prop) (b : E → ℚ) (pick : (E → ℚ) → Finset E) :=
  ∀ c : E → ℚ, (∀ e, 0 ≤ c e) → A (pick c) ∧ ∑ e ∈ pick c, c e ≤ bill c b

def hits (e : E) : List (Finset E) → ℕ
  | [] => 0
  | X::xs => if e ∈ X then hits e xs + 1 else hits e xs

def cost (b : E → ℚ) (N : ℕ) (xs : List (Finset E)) (e : E) :=
  if b e = 0 then 1+2*∑ i, b i else (1+1/(2*N*b e))^hits e xs

def series (b : E → ℚ) (N : ℕ) (pick : (E → ℚ) → Finset E) : ℕ → List (Finset E)
  | 0 => []
  | k+1 =>
    let xs := series b N pick k
    pick (cost b N xs) :: xs

theorem positive (hb : ∀ e, 0 ≤ b e) (N : ℕ) (xs : List (Finset E)) (e : E) :
    0 ≤ cost b N xs e := by
  unfold cost
  split
  · exact add_nonneg zero_le_one (mul_nonneg (by norm_num) (sum_nonneg fun i _ => hb i))
  have := hb e
  positivity

theorem update (hb : ∀ e, 0 ≤ b e) (hn : 0 < N) (xs : List (Finset E)) (X : Finset E) :
    bill (cost b N (X::xs)) b ≤ bill (cost b N xs) b + (∑ e ∈ X, cost b N xs e)/(2*N) := by
  have h : (0:ℚ) < N := by exact_mod_cast hn
  have eq : ∑ e ∈ X, cost b N xs e = ∑ e, if e ∈ X then cost b N xs e else 0 :=
    by rw [sum_ite_mem,univ_inter]
  rw [eq,div_eq_mul_inv,sum_mul,bill,bill,← sum_add_distrib]
  apply sum_le_sum
  intro e _
  by_cases hx : e ∈ X
  · rw [ite_eq_left hx]
    by_cases z : b e = 0
    · rw [z,mul_zero,mul_zero,zero_add]
      exact mul_nonneg (positive hb _ _ _) (by positivity)
    simp only [cost,ite_eq_right z,hits,ite_eq_left hx,pow_succ]
    apply le_of_eq
    field_simp
  simp [cost,hits,hx]

theorem potential (hb : ∀ e, 0 ≤ b e) (hn : 0 < N) (o : Oracle A b pick)
    (k : ℕ) (hk : k ≤ N) :
    let xs := series b N pick k
    xs.length = k ∧ (∀ X ∈ xs, A X) ∧
    (∀ e, b e = 0 → hits e xs = 0) ∧
    bill (cost b N xs) b * (2*N-k) ≤ (∑ e, b e)*(2*N) := by
  have np : (0:ℚ) < N := by exact_mod_cast hn
  induction k with
  | zero =>
    have eq : bill (cost b N []) b = ∑ e, b e := by
      apply sum_congr rfl
      intro i _
      by_cases z : b i = 0 <;> simp [cost,hits,z]
    simp [series,eq,hits]
  | succ k ih =>
    let xs := series b N pick k
    let c := cost b N xs
    let X := pick c
    obtain ⟨l,v,f,t⟩ := ih (by omega)
    have cp : ∀ i, 0 ≤ c i := positive hb N xs
    obtain ⟨a,d⟩ := o c cp
    have kp : (k:ℚ)+1 ≤ N := by exact_mod_cast hk
    have p : 0 ≤ bill c b := sum_nonneg fun i _ => mul_nonneg (cp i) (hb i)
    change bill c b * _ ≤ _ at t
    have cap : bill c b ≤ 2*∑ e, b e := by
      apply le_of_mul_le_mul_right _ np
      linarith [mul_nonneg p (show 0 ≤ (N:ℚ)-k by linarith)]
    change (X::xs).length = _ ∧ _
    refine ⟨by simp [xs,l],List.forall_mem_cons.mpr ⟨a,v⟩,?_,?_⟩
    · intro i z
      have no : i ∉ X := by
        intro yes
        have u := (single_le_sum (f:=c) (fun j _ => cp j) yes).trans (d.trans cap)
        simp [c,cost,z] at u
        exact one_pos.not_ge u
      change hits i (X::xs) = _
      simpa [hits,no] using f i z
    · have u : bill (cost b N (X::xs)) b ≤ bill c b + bill c b/(2*N) :=
        (update hb hn xs X).trans (add_le_add (le_refl _) (div_le_div_of_nonneg_right d (by positivity)))
      rw [Nat.cast_succ]
      apply le_trans (mul_le_mul_of_nonneg_right u (by linarith : (0:ℚ) ≤ 2*N-(k+1)))
      apply le_trans _ t
      field_simp
      linarith only [p,mul_nonneg p (Nat.cast_nonneg (α:=ℚ) k)]
end Directed.LDD
