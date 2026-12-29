import Directed.FairCore
namespace Directed.Fair.Code
variable {X : Type}

/-- Count the fair bits really read, one comparison and at most one
doubling and one subtraction per transition. -/
def spent : List Bool → Code X → ℕ
  | [],_ => 0
  | _::_,.emit _ => 0
  | b::t,.fork q l r => spent t ((fork q l r).step b) + 1

def pending : Code X → ℝ
  | .emit _ => 0
  | .fork _ _ _ => 1

noncomputable def fair : ℕ → (List Bool → ℝ) → ℝ
  | 0,f => f []
  | n+1,f => (fair n (fun t => f (false::t)) + fair n (fun t => f (true::t)))/2

theorem monotone (n : ℕ) (f g : List Bool → ℝ)
    (h : ∀ t, t.length = n → f t ≤ g t) : fair n f ≤ fair n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    rw [fair,fair]
    exact div_le_div_of_nonneg_right (add_le_add
      (ih _ _ fun t ht => h _ (by simp [ht])) (ih _ _ fun t ht => h _ (by simp [ht]))) (by norm_num)

theorem const (n : ℕ) (a : ℝ) : fair n (fun _ => a) = a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fair,ih]; ring

theorem plus (n : ℕ) (f g : List Bool → ℝ) :
    fair n (fun t => f t + g t) = fair n f + fair n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => rw [fair,fair,fair]; simp only [ih]; ring

theorem mul (n : ℕ) (a : ℝ) (f : List Bool → ℝ) :
    fair n (fun t => a*f t) = a*fair n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [fair,fair]; simp only [ih]; ring

theorem expectation (n : ℕ) (c : Code X) :
    fair n (fun t => (spent t c:ℝ)) ≤ 2*(c.depth:ℝ) := by
  induction n generalizing c with
  | zero => simp [fair,spent]
  | succ n ih =>
    cases c with
    | emit => simp [fair,spent,const,depth]
    | fork q l r =>
      let c := fork q l r
      have drop : (c.step false).depth + (c.step true).depth + 1 ≤ 2*c.depth := by
        simp only [c,step,Bool.false_eq_true,↓reduceIte]
        split <;> simp only [depth] <;> omega
      have e : ((c.step false).depth:ℝ) + (c.step true).depth + 1 ≤ 2*(c.depth:ℝ) := by
        exact_mod_cast drop
      rw [fair]
      simp only [spent,Nat.cast_add,Nat.cast_one,plus,const]
      change (_ + _ : ℝ)/2 ≤ 2*(c.depth:ℝ)
      linarith only [ih (c.step false),ih (c.step true),e]

theorem all_read (t : List Bool) (c : Code X) :
    t.length*pending (read t c) ≤ (spent t c:ℝ) ∧ pending (read t c) ≤ 1 := by
  induction t generalizing c with
  | nil => cases c <;> simp [read,pending,spent]
  | cons b t ih =>
    cases c with
    | emit => simp [stable,pending,spent]
    | fork q l r =>
      rw [read,spent,List.length_cons,Nat.cast_add,Nat.cast_add,Nat.cast_one]
      obtain ⟨e,h⟩ := ih ((fork q l r).step b)
      exact ⟨by linarith,h⟩

noncomputable def tail (n : ℕ) (c : Code X) := fair n (fun t => pending (read t c))

theorem tail_bound (n : ℕ) (c : Code X) : n*c.tail n ≤ 2*(c.depth:ℝ) := by
  rw [tail,← mul]
  exact (monotone _ _ _ fun t ht => by rw [← ht]; exact (all_read t c).1).trans (expectation _ _)

theorem almost_sure (c : Code X) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, c.tail n < ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2*(c.depth:ℝ)/ε)
  refine ⟨N,fun n hn => ?_⟩
  have h : 2*(c.depth:ℝ)/ε < n := hN.trans_le (Nat.cast_le.mpr hn)
  exact lt_of_mul_lt_mul_left ((tail_bound n c).trans_lt ((div_lt_iff₀ he).mp h)) (Nat.cast_nonneg _)
end Directed.Fair.Code
